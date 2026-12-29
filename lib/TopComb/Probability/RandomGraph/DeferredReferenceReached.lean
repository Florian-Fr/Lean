module

public import TopComb.Probability.RandomGraph.DeferredReferenceFresh

@[expose] public section

/-! # Reference scheduler only tests actually discovered clique ridges -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V A X : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem reference_discoveredFacets_mono (G : SimpleGraph V) (d : ℕ) {A B : Finset V}
    (h : A ⊆ B) : discoveredFacets G d A ⊆ discoveredFacets G d B := by
  intro U hU
  obtain ⟨hs,hc,hcl⟩ := (mem_discoveredFacets_iff G d A U).1 hU
  exact (mem_discoveredFacets_iff G d B U).2 ⟨hs.trans h,hc,hcl⟩

omit [Fintype V] in
theorem reference_discoveredRidges_mono (G : SimpleGraph V) (d : ℕ) {A B : Finset V}
    (h : A ⊆ B) : discoveredRidges G d A ⊆ discoveredRidges G d B := by
  intro S hS
  obtain ⟨U,hU,hSU⟩ := mem_biUnion.1 hS
  exact mem_biUnion.2 ⟨U,reference_discoveredFacets_mono G d h hU,hSU⟩

/-- Both the frozen pending suffix and the already tested set consist of
actual discovered ridges. -/
def ReferenceReached (G : SimpleGraph V) (d : ℕ) (state : RefState V A X) : Prop :=
  (∀ S ∈ state.data.pending,S ∈ discoveredRidges G d state.oracle.breadth.arrived) ∧
    state.oracle.breadth.tested ⊆ discoveredRidges G d state.oracle.breadth.arrived

omit [Fintype V] in
theorem referenceReached_initial (G : SimpleGraph V) (d : ℕ) (root : Finset V)
    (L : ℕ) (labels : X) : ReferenceReached G d (addressedBreadthInitial (A:=A) root L labels) := by
  simp [ReferenceReached,addressedBreadthInitial,CliqueBreadthState.initial]

omit [Fintype V] in
theorem ReferenceReached.nextPending_reached (G : SimpleGraph V) (d : ℕ)
    (state : RefState V A X) (hv : ReferenceValid G d state) (hr : ReferenceReached G d state) :
    ∀ S ∈ state.data.nextPending d state.oracle,S∈discoveredRidges G d state.oracle.breadth.arrived := by
  cases hp : state.data.pending with
  | nil =>
    by_cases he : state.data.remaining=0
    · simp [AddressedBreadthData.nextPending,hp,he]
    · have hk := (congrArg (addressedPending d) hv.known).trans (addressedPending_actual G d _)
      simp [AddressedBreadthData.nextPending,hp,he,hk]
      intro S hS
      exact (mem_sdiff.1 hS).1
  | cons S l =>
    simpa [AddressedBreadthData.nextPending,hp] using hr.1

theorem referenceNext_reached (scheme : RidgeAddressScheme V A X) (d : ℕ)
    (G : SimpleGraph V) (fallback : A) (state next : RefState V A X)
    (hv : ReferenceValid G d state) (hr : ReferenceReached G d state)
    (hn : referenceNext scheme d G fallback state=some next) : ReferenceReached G d next := by
  unfold referenceNext at hn
  cases hp : state.data.nextPending d state.oracle with
  | nil => simp [hp] at hn
  | cons S l =>
    simp only [hp,Option.some.injEq] at hn
    subst next
    have hs := (hv.nextPending_valid G d state).1 S (by rw [hp]; exact List.mem_cons_self)
    have hreach := hr.nextPending_reached G d state hv
    rw [hp] at hreach
    let a := ((scheme.address state.data.labels S).getD (fallback,fallback)).1
    let nxt := state.after (addressedBreadthPolicy d scheme) S a ((state.oracle.test S).actualPath G)
    obtain ⟨hOracle,_,hpending,_⟩ := addressedBreadth_after_actual scheme d G state S a
      hv.known hv.evidence hs.1
    have hnP : nxt.data.pending=l := by simpa [hp] using hpending
    have hmono := reference_discoveredRidges_mono G d (state.oracle.breadth.arrived_subset_test G S)
    change ReferenceReached G d nxt
    constructor
    · rw [hnP,hOracle]
      intro T hT
      exact hmono (hreach T (List.mem_cons_of_mem _ hT))
    · rw [hOracle]
      intro T hT
      change T ∈ insert S state.oracle.breadth.tested at hT
      rcases mem_insert.1 hT with rfl | hT
      · exact hmono (hreach _ List.mem_cons_self)
      · exact hmono (hr.2 hT)

end TopComb.RandomGraph
