module

public import TopComb.Probability.RandomGraph.DeferredProgramHitBound
public import TopComb.Probability.RandomGraph.DeferredCliqueBreadth

@[expose] public section

/-! # Real ridge-batch oracle queries and subsequent singleton exposures -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Query each candidate's complete bundle. A failed bundle exposes no individual edges. -/
def candidateBatch (S : Finset V) : List V → BundleProgram V (Finset V)
  | [] => .pure ∅
  | x::xs => .ask ⟨ridgeBundle x S,false⟩ fun b =>
    (candidateBatch S xs).bind fun B => .pure (if b then insert x B else B)

omit [Fintype V] in
theorem eval_candidateBatch (G : SimpleGraph V) (S : Finset V) (xs : List V) :
    (candidateBatch S xs).eval G =
      xs.toFinset.filter (fun x => G ∈ bundleSuccess (ridgeBundle x S)) := by
  induction xs with
  | nil => simp [candidateBatch, BundleProgram.eval]
  | cons x xs ih =>
    simp only [candidateBatch,BundleProgram.eval,BundleProgram.eval_bind,List.toFinset_cons]
    rw [ih]
    by_cases h : G ∈ bundleSuccess (ridgeBundle x S) <;> simp [h,filter_insert]

theorem eval_candidateBatch_outside (G : SimpleGraph V) (A S : Finset V) :
    (candidateBatch S (univ \ A).toList).eval G = ridgeArrivals G A S := by
  simp [eval_candidateBatch,ridgeArrivals]

/-- Known positive edges on two distinct already arrived vertices. -/
def knownInternal (G : SimpleGraph V) (A : Finset V) : Finset (Sym2 V) :=
  (A.offDiag.image fun xy => s(xy.1,xy.2)).filter fun e => e ∈ G.edgeSet

omit [Fintype V] in
theorem mem_knownInternal_iff (G : SimpleGraph V) (A : Finset V) (x y : V) :
    s(x,y) ∈ knownInternal G A ↔ x ∈ A ∧ y ∈ A ∧ G.Adj x y := by
  simp only [knownInternal,mem_filter,mem_image,mem_offDiag,mem_edgeSet]
  constructor
  · rintro ⟨⟨⟨u,v⟩,⟨hu,hv,huv⟩,h⟩,hadj⟩
    simp at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,hadj⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨⟨(x,y),⟨hx,hy,hxy.ne⟩,rfl⟩,hxy⟩

/-- Expose only the still unknown edges of one newly introduced vertex,
excluding its prescribed parent bundle. Each query is marked exceptional. -/
def singletonBatch (x : V) : List V → BundleProgram V (Finset (Sym2 V))
  | [] => .pure ∅
  | y::ys => .ask ⟨{s(x,y)},true⟩ fun b =>
    (singletonBatch x ys).bind fun E => .pure (if b then insert s(x,y) E else E)

omit [Fintype V] in
theorem eval_singletonBatch (G : SimpleGraph V) (x : V) (ys : List V) :
    (singletonBatch x ys).eval G =
      (ridgeBundle x ys.toFinset).filter (fun e => e ∈ G.edgeSet) := by
  induction ys with
  | nil => simp [singletonBatch,BundleProgram.eval,ridgeBundle]
  | cons y ys ih =>
    simp only [singletonBatch,BundleProgram.eval,BundleProgram.eval_bind,List.toFinset_cons]
    rw [ih]
    simp only [ridgeBundle,image_insert,filter_insert]
    by_cases h : G.Adj x y <;> simp [bundleSuccess,h]

/-- Process the successful candidates in order, adding their prescribed
positive bundles and querying every eligible extra edge only once. -/
def introduceCandidates (S : Finset V) : List V → Finset V → Finset (Sym2 V) →
    BundleProgram V (Finset (Sym2 V))
  | [],_,E => .pure E
  | x::xs,A,E =>
    (singletonBatch x (A \ S).toList).bind fun extra =>
      introduceCandidates S xs (insert x A) (E ∪ ridgeBundle x S ∪ extra)

omit [Fintype V] in
theorem knownInternal_insert (G : SimpleGraph V) (A S : Finset V) (x : V)
    (hx : x ∉ A) (hS : S ⊆ A) (hs : G ∈ bundleSuccess (ridgeBundle x S)) :
    knownInternal G (insert x A) =
      knownInternal G A ∪ ridgeBundle x S ∪
        (ridgeBundle x (A \ S)).filter (fun e => e ∈ G.edgeSet) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [mem_knownInternal_iff,mem_union,mem_filter,ridgeBundle,mem_image]
    have ha := (mem_bundleSuccess_ridgeBundle_iff G x S).1 hs
    constructor
    · rintro ⟨hu,hv,hadj⟩
      rcases mem_insert.1 hu with rfl | huA
      · have hv' : v ∈ A := (mem_insert.1 hv).resolve_left (Ne.symm hadj.ne)
        by_cases hsv : v ∈ S
        · exact Or.inl (Or.inr ⟨v,hsv,rfl⟩)
        · exact Or.inr ⟨⟨v,mem_sdiff.2 ⟨hv',hsv⟩,rfl⟩,by simpa using hadj⟩
      · rcases mem_insert.1 hv with rfl | hv
        · by_cases hsu : u ∈ S
          · exact Or.inl (Or.inr ⟨u,hsu,Sym2.eq_swap⟩)
          · exact Or.inr ⟨⟨u,mem_sdiff.2 ⟨huA,hsu⟩,Sym2.eq_swap⟩,by simpa using hadj⟩
        · exact Or.inl (Or.inl ⟨huA,hv,hadj⟩)
    · rintro ((⟨hu,hv,hadj⟩ | ⟨y,hy,he⟩) | ⟨⟨y,hy,he⟩,hedge⟩)
      · exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,hadj⟩
      · simp at he
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨mem_insert_self _ _,mem_insert_of_mem (hS hy),ha y hy⟩
        · exact ⟨mem_insert_of_mem (hS hy),mem_insert_self _ _,(ha y hy).symm⟩
      · simp at he
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_sdiff.1 hy).1,by simpa using hedge⟩
        · exact ⟨mem_insert_of_mem (mem_sdiff.1 hy).1,mem_insert_self _ _,by simpa using hedge⟩

omit [Fintype V] in
theorem eval_introduceCandidates (G : SimpleGraph V) (S A : Finset V) (xs : List V)
    (hS : S ⊆ A) (hxs : xs.Nodup) (hnew : ∀ x ∈ xs, x ∉ A)
    (hs : ∀ x ∈ xs, G ∈ bundleSuccess (ridgeBundle x S)) :
    (introduceCandidates S xs A (knownInternal G A)).eval G =
      knownInternal G (A ∪ xs.toFinset) := by
  induction xs generalizing A with
  | nil => simp [introduceCandidates,BundleProgram.eval]
  | cons x xs ih =>
    have hx := hnew x (by simp)
    have hxs' := List.nodup_cons.1 hxs
    simp only [introduceCandidates,BundleProgram.eval_bind,eval_singletonBatch,
      Finset.toList_toFinset]
    rw [← knownInternal_insert G A S x hx hS (hs x (by simp))]
    rw [ih (insert x A) (hS.trans (subset_insert _ _)) hxs'.2]
    · congr 1
      ext y
      simp
    · intro y hy h
      rcases mem_insert.1 h with rfl | h
      · exact hxs'.1 hy
      · exact hnew y (List.mem_cons_of_mem _ hy) h
    · exact fun y hy => hs y (List.mem_cons_of_mem _ hy)


/-- An oracle state contains only the graph information exposed by the queries. -/
structure CliqueOracleState (V : Type) [DecidableEq V] where
  /-- The reached vertices and the tested ridges. -/
  breadth : CliqueBreadthState V
  /-- The edges between reached vertices. -/
  known : Finset (Sym2 V)

/-- Retain the actual graph state together with its fully exposed arrived edges. -/
def CliqueOracleState.ofActual (G : SimpleGraph V) (state : CliqueBreadthState V) :
    CliqueOracleState V := ⟨state,knownInternal G state.arrived⟩

omit [Fintype V] in
theorem discoveredFacets_knownInternal (G : SimpleGraph V) (d : ℕ) (A : Finset V) :
    discoveredFacets (SimpleGraph.fromEdgeSet (↑(knownInternal G A))) d A =
      discoveredFacets G d A := by
  ext U
  rw [mem_discoveredFacets_iff,mem_discoveredFacets_iff]
  constructor <;> rintro ⟨hsub,hcard,hcl⟩ <;> refine ⟨hsub,hcard,?_⟩
  · intro x hx y hy hxy
    exact ((mem_knownInternal_iff G A x y).1 ((SimpleGraph.fromEdgeSet_adj _).1
      (hcl hx hy hxy)).1).2.2
  · intro x hx y hy hxy
    exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨(mem_knownInternal_iff G A x y).2
      ⟨hsub hx,hsub hy,hcl hx hy hxy⟩,hxy⟩

omit [Fintype V] in
theorem discoveredRidges_knownInternal (G : SimpleGraph V) (d : ℕ) (A : Finset V) :
    discoveredRidges (SimpleGraph.fromEdgeSet (↑(knownInternal G A))) d A =
      discoveredRidges G d A := by
  unfold discoveredRidges
  rw [discoveredFacets_knownInternal]

/-- Actual implementation of one complete ridge test, with no access to the
graph except through the recorded candidate and singleton requests. -/
def CliqueOracleState.test (S : Finset V) (state : CliqueOracleState V) :
    BundleProgram V (CliqueOracleState V) :=
  (candidateBatch S (univ \ state.breadth.arrived).toList).bind fun B =>
    (introduceCandidates S B.toList state.breadth.arrived state.known).bind fun E =>
      .pure ⟨⟨state.breadth.arrived ∪ B,insert S state.breadth.tested,
        state.breadth.parents ++ B.toList.map (fun x => (x,S))⟩,E⟩

theorem CliqueOracleState.eval_test (G : SimpleGraph V) (state : CliqueBreadthState V)
    (S : Finset V) (hS : S ⊆ state.arrived) :
    ((CliqueOracleState.ofActual G state).test S).eval G =
      CliqueOracleState.ofActual G (state.test G S) := by
  simp only [CliqueOracleState.test,BundleProgram.eval_bind,CliqueOracleState.ofActual,
    eval_candidateBatch_outside, BundleProgram.eval]
  rw [eval_introduceCandidates G S state.arrived _ hS (Finset.nodup_toList _)]
  · simp [CliqueBreadthState.test]
  · intro x hx
    exact ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).1
  · intro x hx
    exact (mem_bundleSuccess_ridgeBundle_iff G x S).2
      ((mem_ridgeArrivals_iff G state.arrived S x).1 (mem_toList.1 hx)).2

/-- Run the frozen list of pending ridges using only oracle requests. -/
def CliqueOracleState.testList : List (Finset V) → CliqueOracleState V →
    BundleProgram V (CliqueOracleState V)
  | [],state => .pure state
  | S::rest,state => (state.test S).bind (testList rest)

theorem CliqueOracleState.eval_testList (G : SimpleGraph V) (state : CliqueBreadthState V)
    (l : List (Finset V)) (hsub : ∀ S ∈ l, S ⊆ state.arrived) :
    (testList l (ofActual G state)).eval G = ofActual G (state.testList G l) := by
  induction l generalizing state with
  | nil => rfl
  | cons S l ih =>
    simp only [testList,BundleProgram.eval_bind,CliqueBreadthState.testList]
    rw [eval_test G state S (hsub S List.mem_cons_self)]
    apply ih
    intro T hT
    exact (hsub T (List.mem_cons_of_mem _ hT)).trans (state.arrived_subset_test G S)

/-- One breadth-first round in the actual decision tree. -/
def CliqueOracleState.round (d : ℕ) (state : CliqueOracleState V) :
    BundleProgram V (CliqueOracleState V) :=
  state.testList ((state.breadth.pending (SimpleGraph.fromEdgeSet (↑state.known)) d).toList)

theorem CliqueOracleState.eval_round (G : SimpleGraph V) (state : CliqueBreadthState V) (d : ℕ) :
    ((ofActual G state).round d).eval G = ofActual G (state.round G d) := by
  unfold CliqueOracleState.round CliqueBreadthState.round
  simp only [ofActual,CliqueBreadthState.pending,discoveredRidges_knownInternal]
  apply eval_testList
  intro S hS
  exact discoveredRidges_subset_arrived (mem_sdiff.1 (mem_toList.1 hS)).1

/-- The root has no exceptional edges: its clique edges are given as initial evidence. -/
def rootEdgeSet (root : Finset V) : Finset (Sym2 V) :=
  root.offDiag.image fun xy => s(xy.1,xy.2)

omit [Fintype V] in
theorem knownInternal_root (G : SimpleGraph V) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) : knownInternal G root = rootEdgeSet root := by
  unfold knownInternal rootEdgeSet
  apply filter_eq_self.2
  intro e he
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.1 he
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.1 hxy
  exact (mem_edgeSet G).2 (hroot hx hy hn)

/-- L rounds, initialized from the given root clique, using only the oracle. -/
def runCliqueOracle (d : ℕ) (root : Finset V) : ℕ → BundleProgram V (CliqueOracleState V)
  | 0 => .pure ⟨CliqueBreadthState.initial root,rootEdgeSet root⟩
  | L+1 => (runCliqueOracle d root L).bind (CliqueOracleState.round d)

/-- The full finite query program computes exactly the graph-defined breadth
exploration conditional on its root being a clique. -/
theorem eval_runCliqueOracle (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (hroot : G.IsClique (root : Set V)) (L : ℕ) :
    (runCliqueOracle d root L).eval G = CliqueOracleState.ofActual G (runCliqueBreadth G d root L) := by
  induction L with
  | zero => simp [runCliqueOracle,runCliqueBreadth,BundleProgram.eval,CliqueOracleState.ofActual,
      CliqueBreadthState.initial,knownInternal_root G root hroot]
  | succ L ih =>
    simp only [runCliqueOracle,BundleProgram.eval_bind,ih,runCliqueBreadth]
    exact CliqueOracleState.eval_round G _ d

end TopComb.RandomGraph
