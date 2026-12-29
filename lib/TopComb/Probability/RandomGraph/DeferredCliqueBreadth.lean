module

public import TopComb.Probability.RandomGraph.DeferredGraphHistory
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Actual breadth-first ridge tests in a flag complex

The graph oracle tests the full bundle from a candidate new vertex to a
ridge. In each round the pending ridge list is frozen at its beginning.
Every recorded tested ridge is thereafter complete: all cliques containing
that ridge have arrived. Consequently after L complete rounds every
d-clique-adjacency path of length at most L from the root has been explored.

This is the actual graph exploration on the vertex sets; it does not yet
encode the stopping caps, exceptional edge counts, or stochastic coupling.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The bundle tested for a single candidate vertex x and a ridge S. -/
def ridgeBundle (x : V) (S : Finset V) : Finset (Sym2 V) :=
  S.image fun y => s(x,y)

omit [Fintype V] in
theorem mem_bundleSuccess_ridgeBundle_iff (G : SimpleGraph V) (x : V) (S : Finset V) :
    G ∈ bundleSuccess (ridgeBundle x S) ↔ ∀ y ∈ S, G.Adj x y := by
  constructor
  · intro h y hy
    exact (SimpleGraph.mem_edgeSet G).1 (h _ (mem_image_of_mem _ hy))
  · intro h e he
    obtain ⟨y,hy,rfl⟩ := mem_image.1 he
    exact (SimpleGraph.mem_edgeSet G).2 (h y hy)

omit [Fintype V] in
theorem card_ridgeBundle (x : V) (S : Finset V) :
    (ridgeBundle x S).card = S.card := by
  unfold ridgeBundle
  apply card_image_of_injective
  intro y z h
  simp at h
  exact h.elim id (fun h => h.2.trans h.1)

omit [Fintype V] in
theorem ridgeBundle_loopless {x : V} {S : Finset V} (hx : x ∉ S) :
    ∀ e ∈ ridgeBundle x S, ¬ e.IsDiag := by
  intro e he
  obtain ⟨y,hy,rfl⟩ := mem_image.1 he
  simp only [Sym2.mk_isDiag_iff]
  exact fun h => hx (h ▸ hy)

/-- All successful outside vertices in this complete all-or-nothing ridge test. -/
def ridgeArrivals (G : SimpleGraph V) (A S : Finset V) : Finset V :=
  (univ \ A).filter fun x => G ∈ bundleSuccess (ridgeBundle x S)

theorem mem_ridgeArrivals_iff (G : SimpleGraph V) (A S : Finset V) (x : V) :
    x ∈ ridgeArrivals G A S ↔ x ∉ A ∧ ∀ y ∈ S, G.Adj x y := by
  simp [ridgeArrivals,mem_bundleSuccess_ridgeBundle_iff]

theorem ridgeArrivals_disjoint (G : SimpleGraph V) (A S : Finset V) :
    Disjoint A (ridgeArrivals G A S) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact ((mem_ridgeArrivals_iff G A S x).1 hx').1 hx

/-- State of the graph-defined exploration at the end of a ridge test.
Parents record the ridge used for each ordinary arrival; the root vertices
have no parent record. -/
structure CliqueBreadthState (V : Type) [DecidableEq V] where
  /-- The vertices that have been reached. -/
  arrived : Finset V
  /-- The ridges that have been tested. -/
  tested : Finset (Finset V)
  /-- The reached vertices with the ridges that added them. -/
  parents : List (V × Finset V)

/-- The initial state before any ridge of the root is tested. -/
def CliqueBreadthState.initial (root : Finset V) : CliqueBreadthState V :=
  ⟨root,∅,[]⟩

/-- All (d+1)-cliques recognized from the arrived vertices. At the end of
every test their mutual edges have been revealed. -/
def discoveredFacets (G : SimpleGraph V) (d : ℕ) (A : Finset V) :
    Finset (Finset V) :=
  (A.powersetCard (d+1)).filter fun U => G.IsClique (U : Set V)

omit [Fintype V] in
theorem mem_discoveredFacets_iff (G : SimpleGraph V) (d : ℕ) (A U : Finset V) :
    U ∈ discoveredFacets G d A ↔ U ⊆ A ∧ U.card=d+1 ∧ G.IsClique (U : Set V) := by
  simp [discoveredFacets,mem_powersetCard,and_assoc]

/-- Every d-subset of a recognized facet is a reached ridge. -/
def discoveredRidges (G : SimpleGraph V) (d : ℕ) (A : Finset V) :
    Finset (Finset V) :=
  (discoveredFacets G d A).biUnion fun U => U.powersetCard d

omit [Fintype V] in
theorem discoveredRidges_subset_arrived {G : SimpleGraph V} {d : ℕ} {A S : Finset V}
    (hS : S ∈ discoveredRidges G d A) : S ⊆ A := by
  obtain ⟨U,hU,hSU⟩ := mem_biUnion.1 hS
  exact (mem_powersetCard.1 hSU).1.trans ((mem_discoveredFacets_iff G d A U).1 hU).1

/-- One completed ridge test, with candidates filtered against the old
arrived set, then all successes introduced in a deterministic list order. -/
def CliqueBreadthState.test (G : SimpleGraph V) (S : Finset V) (state : CliqueBreadthState V) :
    CliqueBreadthState V :=
  let B := ridgeArrivals G state.arrived S
  ⟨state.arrived ∪ B,insert S state.tested,
    state.parents ++ B.toList.map (fun x => (x,S))⟩

theorem CliqueBreadthState.arrived_subset_test (G : SimpleGraph V) (S : Finset V)
    (state : CliqueBreadthState V) :
    state.arrived ⊆ (state.test G S).arrived := subset_union_left

theorem CliqueBreadthState.tested_subset_test (G : SimpleGraph V) (S : Finset V)
    (state : CliqueBreadthState V) :
    state.tested ⊆ (state.test G S).tested := subset_insert _ _

theorem CliqueBreadthState.card_arrived_test (G : SimpleGraph V) (S : Finset V)
    (state : CliqueBreadthState V) :
    (state.test G S).arrived.card = state.arrived.card +
      (ridgeArrivals G state.arrived S).card := by
  exact card_union_of_disjoint (ridgeArrivals_disjoint G state.arrived S)

/-- Every clique containing a previously tested ridge has entirely arrived.
We state the invariant for cliques of any size, since the oracle in fact
tests every candidate vertex. -/
def CliqueBreadthState.covered (G : SimpleGraph V) (state : CliqueBreadthState V) : Prop :=
  ∀ S ∈ state.tested, ∀ U : Finset V, G.IsClique (U : Set V) → S ⊆ U → U ⊆ state.arrived

omit [Fintype V] in
theorem CliqueBreadthState.covered_initial (G : SimpleGraph V) (root : Finset V) :
    (CliqueBreadthState.initial root).covered G := by
  simp [CliqueBreadthState.covered,CliqueBreadthState.initial]

/-- A newly completed ridge test discovers all vertices in every clique
containing the tested ridge. -/
theorem CliqueBreadthState.clique_subset_arrived_test (G : SimpleGraph V)
    (state : CliqueBreadthState V) (S : Finset V) (hS : S ⊆ state.arrived)
    (U : Finset V) (hU : G.IsClique (U : Set V)) (hSU : S ⊆ U) :
    U ⊆ (state.test G S).arrived := by
  intro x hx
  by_cases ha : x ∈ state.arrived
  · exact mem_union_left _ ha
  · apply mem_union_right _
    apply (mem_ridgeArrivals_iff G state.arrived S x).2
    refine ⟨ha,fun y hy => ?_⟩
    exact hU (by exact hx) (by exact hSU hy) (fun h => ha (h ▸ hS hy))

theorem CliqueBreadthState.covered_test (G : SimpleGraph V)
    (state : CliqueBreadthState V) (S : Finset V) (hS : S ⊆ state.arrived)
    (hcov : state.covered G) : (state.test G S).covered G := by
  intro T hT U hU hTU
  rcases mem_insert.1 hT with rfl | ht
  · exact state.clique_subset_arrived_test G T hS U hU hTU
  · exact (hcov T ht U hU hTU).trans (state.arrived_subset_test G S)

/-- Finish a fixed finite sequence of ridge tests. -/
def CliqueBreadthState.testList (G : SimpleGraph V) :
    List (Finset V) → CliqueBreadthState V → CliqueBreadthState V
  | [],state => state
  | S::l,state => CliqueBreadthState.testList G l (state.test G S)

theorem CliqueBreadthState.arrived_subset_testList (G : SimpleGraph V)
    (l : List (Finset V)) (state : CliqueBreadthState V) :
    state.arrived ⊆ (state.testList G l).arrived := by
  induction l generalizing state with
  | nil => exact subset_rfl
  | cons S l ih => exact (state.arrived_subset_test G S).trans (ih (state.test G S))

theorem CliqueBreadthState.tested_subset_testList (G : SimpleGraph V)
    (l : List (Finset V)) (state : CliqueBreadthState V) :
    state.tested ⊆ (state.testList G l).tested := by
  induction l generalizing state with
  | nil => exact subset_rfl
  | cons S l ih => exact (state.tested_subset_test G S).trans (ih (state.test G S))

theorem CliqueBreadthState.mem_tested_testList (G : SimpleGraph V)
    (l : List (Finset V)) (state : CliqueBreadthState V) {S : Finset V} (hS : S ∈ l) :
    S ∈ (state.testList G l).tested := by
  induction l generalizing state with
  | nil => simp at hS
  | cons T l ih =>
    rcases List.mem_cons.1 hS with rfl | h
    · exact (tested_subset_testList G l (state.test G S)) (mem_insert_self _ _)
    · exact ih (state.test G T) h

theorem CliqueBreadthState.covered_testList (G : SimpleGraph V)
    (l : List (Finset V)) (state : CliqueBreadthState V)
    (hsub : ∀ S ∈ l, S ⊆ state.arrived) (hcov : state.covered G) :
    (state.testList G l).covered G := by
  induction l generalizing state with
  | nil => exact hcov
  | cons S l ih =>
    have hS := hsub S List.mem_cons_self
    apply ih (state.test G S)
    · intro T hT
      exact (hsub T (List.mem_cons_of_mem _ hT)).trans (state.arrived_subset_test G S)
    · exact state.covered_test G S hS hcov

/-- Pending ridges are frozen at the start of the round. -/
def CliqueBreadthState.pending (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V) :
    Finset (Finset V) := discoveredRidges G d state.arrived \ state.tested

/-- A complete breadth-first round. Newly reached ridges wait for the next round. -/
def CliqueBreadthState.round (G : SimpleGraph V) (d : ℕ) (state : CliqueBreadthState V) :
    CliqueBreadthState V :=
  state.testList G (state.pending G d).toList

theorem CliqueBreadthState.arrived_subset_round (G : SimpleGraph V)
    (d : ℕ) (state : CliqueBreadthState V) : state.arrived ⊆ (state.round G d).arrived :=
  arrived_subset_testList G _ state

theorem CliqueBreadthState.covered_round (G : SimpleGraph V)
    (d : ℕ) (state : CliqueBreadthState V) (hcov : state.covered G) :
    (state.round G d).covered G := by
  apply covered_testList
  · intro S hS
    exact discoveredRidges_subset_arrived (mem_sdiff.1 (mem_toList.1 hS)).1
  · exact hcov

/-- Every reached ridge is tested by the end of the next complete round. -/
theorem CliqueBreadthState.mem_tested_round (G : SimpleGraph V)
    (d : ℕ) (state : CliqueBreadthState V) {S : Finset V}
    (hS : S ∈ discoveredRidges G d state.arrived) : S ∈ (state.round G d).tested := by
  by_cases hs : S ∈ state.tested
  · exact tested_subset_testList G _ state hs
  · exact mem_tested_testList G _ state (mem_toList.2 (mem_sdiff.2 ⟨hS,hs⟩))

/-- One round reaches every clique sharing a ridge with an already arrived
d-simplex. The dimension d is indexed by its d+1 vertices. -/
theorem CliqueBreadthState.arrived_round_of_adjacent (G : SimpleGraph V)
    (d : ℕ) (state : CliqueBreadthState V) (hcov : state.covered G)
    {U W : Finset V} (hU : U ∈ discoveredFacets G d state.arrived)
    (hW : G.IsClique (W : Set V)) (hcard : (U ∩ W).card=d) :
    W ⊆ (state.round G d).arrived := by
  have hR : U ∩ W ∈ discoveredRidges G d state.arrived :=
    mem_biUnion.2 ⟨U,hU,mem_powersetCard.2 ⟨inter_subset_left,hcard⟩⟩
  exact (state.covered_round G d hcov) _ (state.mem_tested_round G d hR)
    W hW inter_subset_right

/-- The actual sequence of complete breadth-first rounds. -/
def runCliqueBreadth (G : SimpleGraph V) (d : ℕ) (root : Finset V) : ℕ → CliqueBreadthState V
  | 0 => CliqueBreadthState.initial root
  | L+1 => (runCliqueBreadth G d root L).round G d

theorem runCliqueBreadth_covered (G : SimpleGraph V) (d : ℕ) (root : Finset V) (L : ℕ) :
    (runCliqueBreadth G d root L).covered G := by
  induction L with
  | zero => exact CliqueBreadthState.covered_initial G root
  | succ L ih => exact CliqueBreadthState.covered_round G d _ ih

/-- A clique at distance at most L in the original dual clique graph,
defined by paths rather than assuming connectedness of the whole graph. -/
def cliqueReachWithin (G : SimpleGraph V) (d : ℕ) (root : Finset V) :
    ℕ → Finset V → Prop
  | 0,U => U=root
  | L+1,U => cliqueReachWithin G d root L U ∨ ∃ W,
      cliqueReachWithin G d root L W ∧ W.card=d+1 ∧ G.IsClique (W : Set V) ∧
      U.card=d+1 ∧ G.IsClique (U : Set V) ∧ (W ∩ U).card=d

/-- Every clique in the ambient radius-L dual ball has all its vertices
arrived after L complete rounds of the actual exploration. -/
theorem cliqueReachWithin_subset_runCliqueBreadth (G : SimpleGraph V) (d : ℕ)
    (root : Finset V) (L : ℕ) {U : Finset V}
    (hU : cliqueReachWithin G d root L U) :
    U ⊆ (runCliqueBreadth G d root L).arrived := by
  induction L generalizing U with
  | zero =>
    change U=root at hU
    subst U
    exact subset_rfl
  | succ L ih =>
    rcases hU with h | ⟨W,hW,hWcard,hWclique,_,hUclique,hinter⟩
    · exact (ih h).trans (CliqueBreadthState.arrived_subset_round G d _)
    · apply CliqueBreadthState.arrived_round_of_adjacent G d _ (runCliqueBreadth_covered G d root L)
      · exact (mem_discoveredFacets_iff G d _ W).2 ⟨ih hW,hWcard,hWclique⟩
      · exact hUclique
      · exact hinter

end TopComb.RandomGraph
