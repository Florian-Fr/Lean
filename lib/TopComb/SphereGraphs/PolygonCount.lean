module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# Counting the vertices and edges of a polygon

A polygon is given here by a finite set `s` of vertices, a finite set `t` of edges and an incidence
relation such that every vertex is on two edges, every edge has two vertices, and an edge is
determined by its vertices. The edges are coloured with two colours; a vertex is two-coloured if its
edges have different colours.

* `TopComb.SphereGraphs.card_eq_and_three_le`: a polygon has the same number `k ≥ 3` of vertices and
  edges.
* `TopComb.SphereGraphs.card_twoColored_add_four_le`: at most `2 k - 4` vertices are two-coloured.
  For `k ≥ 4` this is clear, and a triangle has at most two such vertices by parity. This is the
  estimate in Cauchy's proof of the rigidity of convex polytopes.
-/

@[expose] public section

namespace TopComb.SphereGraphs

open Finset

variable {α β : Type*} {s : Finset α} {t : Finset β} {r : α → β → Prop}
  [∀ a b, Decidable (r a b)]

/-- **A polygon has as many edges as vertices, and at least three.** -/
theorem card_eq_and_three_le (hs : s.Nonempty) (h1 : ∀ a ∈ s, #{b ∈ t | r a b} = 2)
    (h2 : ∀ b ∈ t, #{a ∈ s | r a b} = 2)
    (h3 : ∀ b ∈ t, ∀ b' ∈ t, (∀ a ∈ s, r a b ↔ r a b') → b = b') : #s = #t ∧ 3 ≤ #s := by
  classical
  have h4 : #s = #t := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t) r
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul] at h
    omega
  refine ⟨h4, ?_⟩
  by_contra! h5
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, b', hb, h6⟩ := card_eq_two.1 (h1 a ha)
  have hbt : b ∈ t ∧ b' ∈ t := by
    have h7 : b ∈ ({b, b'} : Finset β) ∧ b' ∈ ({b, b'} : Finset β) := by simp
    rw [← h6, mem_filter, mem_filter] at h7
    exact ⟨h7.1.1, h7.2.1⟩
  have h8 : ∀ e ∈ t, ∀ x ∈ s, r x e := fun e he x hx => by
    have h9 : {a ∈ s | r a e} = s := eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [h2 e he]; omega)
    rw [← h9] at hx
    exact (mem_filter.1 hx).2
  exact hb (h3 b hbt.1 b' hbt.2 fun x hx =>
    ⟨fun _ => h8 b' hbt.2 x hx, fun _ => h8 b hbt.1 x hx⟩)

/-- **A polygon with `k` vertices has at most `2 k - 4` two-coloured vertices**, if its edges have
two colours. -/
theorem card_twoColored_add_four_le (c : β → Bool) (hs : 3 ≤ #s)
    (h1 : ∀ a ∈ s, #{b ∈ t | r a b} = 2) (h2 : ∀ b ∈ t, #{a ∈ s | r a b} = 2)
    [DecidablePred fun a => ∃ b ∈ t, ∃ b' ∈ t, r a b ∧ r a b' ∧ c b = true ∧ c b' = false] :
    #{a ∈ s | ∃ b ∈ t, ∃ b' ∈ t, r a b ∧ r a b' ∧ c b = true ∧ c b' = false} + 4 ≤ 2 * #s := by
  have h3 := card_filter_le s
    fun a => ∃ b ∈ t, ∃ b' ∈ t, r a b ∧ r a b' ∧ c b = true ∧ c b' = false
  by_contra! h4
  have h5 : #s = 3 := by omega
  have h6 : {a ∈ s | ∃ b ∈ t, ∃ b' ∈ t, r a b ∧ r a b' ∧ c b = true ∧ c b' = false} = s :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have h7 : ∀ a ∈ s, #{b ∈ t.filter (c · = true) | r a b} = 1 := fun a ha => by
    have h8 := h1 a ha
    rw [← h6] at ha
    obtain ⟨b, hb, b', hb', hr, hr', hc, hc'⟩ := (mem_filter.1 ha).2
    have hne : b ≠ b' := fun h => by simp [h, hc'] at hc
    classical
    have h9 : ({b, b'} : Finset β) = {b ∈ t | r a b} := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hb, hb', hr, hr']) (by rw [h8, card_pair hne])
    rw [filter_comm, ← h9, filter_insert, filter_singleton]
    simp [hc, hc']
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s)
    (t := t.filter (c · = true)) r
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [sum_congr rfl h7, sum_congr rfl fun b hb => h2 b (mem_filter.1 hb).1, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  omega

end TopComb.SphereGraphs
