module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Hamilton cycles from two perfect matchings

Let `σ` and `τ` be two perfect matchings of a finite set with at least three elements, as
involutions without fixed points. If they connect all elements, then the pairs of `σ` and `τ` are
the edges of a Hamilton cycle. Here "connect" means that a set that is closed under `σ` and `τ` is
empty or the whole set.

## Main results

* `TopComb.Hamiltonicity.exists_isHamiltonianCycle`: **the Hamilton cycle**, as a closed walk at a
  given vertex `v` that begins with the pair of `v` in `σ` and ends with its pair in `τ`.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb.Hamiltonicity

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {σ τ : V → V}

/-- If two perfect matchings connect at least three elements, no pair belongs to both. -/
theorem ne_of_connected (hσ : Function.Involutive σ)
    (hcon : ∀ C : Finset V, (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) → C = ∅ ∨ C = univ)
    (hτ : Function.Involutive τ) (hcard : 3 ≤ Fintype.card V) (v : V) : σ v ≠ τ v := by
  intro h
  have h1 := hcon {v, σ v} (by simp [hσ v]) (by
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl)
    · exact .inr h.symm
    · rw [h, hτ v]
      exact .inl rfl)
  rcases h1 with h1 | h1
  · simp at h1
  · have h2 := card_le_two (a := v) (b := σ v)
    rw [h1, card_univ] at h2
    omega

/-- **Hamilton cycles from two perfect matchings.** Let `σ` and `τ` be involutions of a finite set
with at least three elements such that `v` and `σ v`, and `v` and `τ v`, are adjacent in the graph
`H`, for all `v`. Suppose that only the empty set and the whole set are closed under `σ` and `τ`.
Then for every vertex `v` there is a Hamilton cycle that starts at `v` with the edge to `σ v`, ends
with the edge from `τ v` to `v`, and has exactly the pairs of `σ` and `τ` as edges. -/
theorem exists_isHamiltonianCycle (hσ : Function.Involutive σ) (hτ : Function.Involutive τ)
    (hσH : ∀ v, H.Adj v (σ v)) (hτH : ∀ v, H.Adj v (τ v))
    (hcon : ∀ C : Finset V, (∀ v ∈ C, σ v ∈ C) → (∀ v ∈ C, τ v ∈ C) → C = ∅ ∨ C = univ)
    (hcard : 3 ≤ Fintype.card V) (v : V) :
    ∃ p : H.Walk v v, p.IsHamiltonianCycle ∧ p.snd = σ v ∧ p.penultimate = τ v ∧
      ∀ e, e ∈ p.edges ↔ ∃ a, e = s(a, σ a) ∨ e = s(a, τ a) := by
  classical
  have hne := ne_of_connected hσ hcon hτ hcard
  let K : SimpleGraph V :=
    { Adj := fun a b => b = σ a ∨ b = τ a
      symm := ⟨fun a b => by
        rintro (rfl | rfl)
        · exact .inl (hσ a).symm
        · exact .inr (hτ a).symm⟩
      loopless := ⟨fun a => by
        rintro (h | h)
        · exact (hσH a).ne h
        · exact (hτH a).ne h⟩ }
  have hKH : K ≤ H := fun a b => by
    rintro (rfl | rfl)
    · exact hσH a
    · exact hτH a
  have hnb : ∀ a, K.neighborSet a = {σ a, τ a} := fun a => Set.ext fun b => Iff.rfl
  have hcyc : K.IsCycles := fun a _ => by rw [hnb, Set.ncard_pair (hne a)]
  -- there is one component
  have hsupp : (K.connectedComponentMk v).supp = Set.univ := by
    have hcl : ∀ a b, K.Adj a b → a ∈ (K.connectedComponentMk v).supp →
        b ∈ (K.connectedComponentMk v).supp := fun a b hab ha => by
      rw [ConnectedComponent.mem_supp_iff] at ha ⊢
      rw [← ha]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
    have h := hcon (K.connectedComponentMk v).supp.toFinset
      (fun a ha => Set.mem_toFinset.2 (hcl a _ (.inl rfl) (Set.mem_toFinset.1 ha)))
      (fun a ha => Set.mem_toFinset.2 (hcl a _ (.inr rfl) (Set.mem_toFinset.1 ha)))
    rcases h with h | h
    · have hv : v ∈ (K.connectedComponentMk v).supp.toFinset :=
        Set.mem_toFinset.2 ConnectedComponent.connectedComponentMk_mem
      rw [h] at hv
      simp at hv
    · exact Set.eq_univ_of_forall fun a => Set.mem_toFinset.1 (h ▸ mem_univ a)
  obtain ⟨p, hp, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (v := v)) ⟨σ v, by rw [hnb]; simp⟩
  rw [hsupp] at hpv
  have hmem : ∀ a, a ∈ p.support := fun a => by
    rw [← Walk.mem_verts_toSubgraph, hpv]
    exact Set.mem_univ a
  have hedge : ∀ e, e ∈ p.edges ↔ ∃ a, e = s(a, σ a) ∨ e = s(a, τ a) := fun e => by
    constructor
    · intro he
      induction e with
      | h a b =>
        have h1 : K.Adj a b := p.edges_subset_edgeSet he
        exact ⟨a, h1.imp (fun h => congrArg (fun c => s(a, c)) h) fun h =>
          congrArg (fun c => s(a, c)) h⟩
    · have h1 : ∀ a, p.toSubgraph.neighborSet a = K.neighborSet a := fun a => by
        refine Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a) ?_ (Set.toFinite _)
        rw [hp.ncard_neighborSet_toSubgraph_eq_two (hmem a), hnb, Set.ncard_pair (hne a)]
      have h2 : ∀ a b, K.Adj a b → s(a, b) ∈ p.edges := fun a b hab => by
        rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
        exact (h1 a).ge hab
      rintro ⟨a, rfl | rfl⟩
      · exact h2 _ _ (.inl rfl)
      · exact h2 _ _ (.inr rfl)
  -- one of the two directions begins with the pair of `v` in `σ`
  obtain ⟨q, hq, hqe, hq1, hq2⟩ : ∃ q : K.Walk v v, q.IsHamiltonianCycle ∧
      (∀ e, e ∈ q.edges ↔ e ∈ p.edges) ∧ q.snd = σ v ∧ q.penultimate = τ v := by
    have hh := Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2 ⟨hp, hmem⟩
    have h1 : K.Adj v p.snd := p.adj_snd hp.not_nil
    have h2 : K.Adj v p.penultimate := (p.adj_penultimate hp.not_nil).symm
    have h3 := hp.snd_ne_penultimate
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) h3
    · exact ⟨p, hh, fun _ => Iff.rfl, h1, h2⟩
    · exact ⟨p.reverse, Walk.isHamiltonianCycle_reverse.2 hh, by simp, by simpa using h2,
        by simpa using h1⟩
    · exact absurd (h1.trans h2.symm) h3
  refine ⟨q.mapLe hKH, hq.map (f := .ofLE hKH) Function.bijective_id, ?_, ?_, fun e => ?_⟩
  · simpa [Walk.snd, Walk.mapLe] using hq1
  · simpa [Walk.penultimate, Walk.mapLe] using hq2
  · rw [Walk.edges_mapLe_eq_edges, hqe, hedge]

/-- **The Hamilton path in a Hamilton cycle.** The removal of the vertex `v` from a Hamilton cycle
leaves a path between the two neighbors of `v` on the cycle that visits all other vertices. -/
theorem exists_isPath_of_isHamiltonianCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
    ∃ q : G.Walk p.snd p.penultimate, q.IsPath ∧ ∀ w, w ∈ q.support ↔ w ≠ v := by
  have hlen := hp.isCycle.three_le_length
  have hpath := hp.isCycle.isPath_dropLast
  have hnil : ¬ p.dropLast.Nil := by
    rw [← Walk.length_eq_zero_iff, Walk.length_dropLast]
    omega
  have hsnd : p.dropLast.snd = p.snd := Walk.getVert_dropLast (by omega)
  have hsupp := Walk.cons_support_tail hnil
  refine ⟨p.dropLast.tail.copy hsnd rfl, by simpa using hpath.tail, fun w => ?_⟩
  rw [Walk.support_copy]
  have hw := hp.isHamiltonian_dropLast.mem_support w
  have hnd := hpath.support_nodup
  rw [← hsupp] at hw hnd
  constructor
  · rintro h rfl
    exact (List.nodup_cons.1 hnd).1 h
  · exact fun h => (List.mem_cons.1 hw).resolve_left h

end TopComb.Hamiltonicity
