module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intersection graphs, and the number of edges from vertices of small degree

* `TopComb.intersectionGraph F`: the intersection graph of a family `F` of sets. Its vertices are
  the indices of the family, and two indices are adjacent if their sets have a common point.
* `TopComb.ncard_edgeSet_intersectionGraph`: the edges correspond to the subfamilies of two members
  with a common point.
* `TopComb.isClique_setOf_mem`: the members that contain a given point form a clique.
* `TopComb.ncard_edgeSet_le_of_exists_card_le`: a bound for the number of edges of a graph, if every
  nonempty set `s` of vertices has a vertex with at most `f #s - f (#s - 1)` neighbors in `s`.
* `TopComb.exists_forall_ncard_mem_le`: a finite family of sets has a point of maximal depth.
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι X : Type*}

/-- The **intersection graph** of a family of sets: the vertices are the indices of the family, and
two different indices are adjacent if their sets have a common point. -/
def intersectionGraph (F : ι → Set X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (F i ∩ F j).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem intersectionGraph_adj {F : ι → Set X} {i j : ι} :
    (intersectionGraph F).Adj i j ↔ i ≠ j ∧ (F i ∩ F j).Nonempty := Iff.rfl

/-- The edges of the intersection graph correspond to the subfamilies of two members with a common
point. -/
theorem ncard_edgeSet_intersectionGraph (F : ι → Set X) :
    (intersectionGraph F).edgeSet.ncard =
      {s : Finset ι | #s = 2 ∧ (⋂ i ∈ s, F i).Nonempty}.ncard := by
  classical
  have h : {s : Finset ι | #s = 2 ∧ (⋂ i ∈ s, F i).Nonempty} =
      Sym2.toFinset '' (intersectionGraph F).edgeSet := by
    ext s
    constructor
    · rintro ⟨h2, hs⟩
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
      exact ⟨s(i, j), ⟨hij, by simpa using hs⟩, Sym2.toFinset_mk_eq⟩
    · rintro ⟨e, he, rfl⟩
      induction e with
      | h i j =>
        have he' : i ≠ j ∧ (F i ∩ F j).Nonempty := he
        rw [Sym2.toFinset_mk_eq]
        exact ⟨card_pair he'.1, by simpa using he'.2⟩
  rw [h, Set.ncard_image_of_injective]
  intro e e' hee
  exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, hee, Sym2.mem_toFinset]

/-- The members of a family that contain a given point form a clique of the intersection graph. -/
theorem isClique_setOf_mem (F : ι → Set X) (x : X) :
    (intersectionGraph F).IsClique {i | x ∈ F i} :=
  fun _ hi _ hj hij => ⟨hij, x, hi, hj⟩

/-- If the intersection graph has no clique of `k + 1` vertices, no point lies in more than `k`
members of the family. -/
theorem ncard_setOf_mem_le_of_cliqueFree [Finite ι] {F : ι → Set X} {k : ℕ}
    (h : (intersectionGraph F).CliqueFree (k + 1)) (x : X) : {i | x ∈ F i}.ncard ≤ k := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hk
  rw [Set.ncard_eq_toFinset_card'] at hk
  obtain ⟨t, ht, htk⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hk)
  exact h t ⟨(isClique_setOf_mem F x).subset fun i hi => by simpa using ht hi, htk⟩

/-- No `k + 1` members have a common point if and only if every point lies in at most `k` members.
-/
theorem forall_card_eq_not_nonempty_iff [Finite ι] {F : ι → Set X} {k : ℕ} :
    (∀ s : Finset ι, #s = k + 1 → ¬(⋂ i ∈ s, F i).Nonempty) ↔
      ∀ x, {i | x ∈ F i}.ncard ≤ k := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro h x
    by_contra! hk
    rw [Set.ncard_eq_toFinset_card'] at hk
    obtain ⟨t, ht, htk⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hk)
    exact h t htk ⟨x, Set.mem_iInter₂.2 fun i hi => by simpa using ht hi⟩
  · rintro h s hs ⟨x, hx⟩
    have h1 : (s : Set ι).ncard ≤ {i | x ∈ F i}.ncard :=
      Set.ncard_le_ncard (fun i hi => Set.mem_iInter₂.1 hx i hi) (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have := h x
    omega

/-- A finite family of sets has a point of maximal depth. -/
theorem exists_forall_ncard_mem_le [Finite ι] [Nonempty X] (F : ι → Set X) :
    ∃ x, ∀ y, {i | y ∈ F i}.ncard ≤ {i | x ∈ F i}.ncard := by
  have hfin : (Set.range fun x => {i | x ∈ F i}.ncard).Finite :=
    (Set.finite_le_nat (Nat.card ι)).subset <| by
      rintro _ ⟨x, rfl⟩
      exact Set.ncard_le_card _
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.2 (Set.range_nonempty _)
  obtain ⟨x, hx⟩ := hfin.mem_toFinset.1 (hfin.toFinset.max'_mem hne)
  exact ⟨x, fun y => (le_max' _ _ (hfin.mem_toFinset.2 ⟨y, rfl⟩)).trans hx.ge⟩

section Degeneracy

variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Removing a vertex `a` of `s` decreases the sum of the degrees in `s` by twice the degree of
`a` in `s`. -/
theorem sum_card_filter_adj_erase {s : Finset ι} {a : ι} (ha : a ∈ s) :
    ∑ v ∈ s, #{w ∈ s | G.Adj v w} =
      ∑ v ∈ s.erase a, #{w ∈ s.erase a | G.Adj v w} + 2 * #{w ∈ s | G.Adj a w} := by
  have h1 : ∀ v, #{w ∈ s | G.Adj v w} =
      #{w ∈ s.erase a | G.Adj v w} + if G.Adj v a then 1 else 0 := by
    intro v
    conv_lhs => rw [← insert_erase ha, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have h2 : #{w ∈ s | G.Adj a w} = ∑ v ∈ s.erase a, if G.Adj v a then 1 else 0 := by
    rw [h1 a, ite_eq_right (G.loopless.irrefl a), add_zero, card_filter]
    simp only [G.adj_comm]
  rw [← add_sum_erase s _ ha, sum_congr rfl fun v _ => h1 v, sum_add_distrib, ← h2]
  ring

/-- **Edges from vertices of small degree.** If every nonempty set `s` of vertices of a finite graph
has a vertex with at most `f #s - f (#s - 1)` neighbors in `s`, and `0 ≤ f 0`, then a graph with `n`
vertices has at most `f n` edges. -/
theorem card_edgeFinset_le_of_exists_card_le [Fintype ι] {f : ℕ → ℝ} (h0 : 0 ≤ f 0)
    (h : ∀ s : Finset ι, s.Nonempty →
      ∃ v ∈ s, f (#s - 1) + #{w ∈ s | G.Adj v w} ≤ f #s) :
    (#G.edgeFinset : ℝ) ≤ f (Fintype.card ι) := by
  have key : ∀ (n : ℕ) (s : Finset ι), #s = n →
      ((∑ v ∈ s, #{w ∈ s | G.Adj v w} : ℕ) : ℝ) ≤ 2 * f n := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [card_eq_zero.1 hs]
      simpa using h0
    | succ n ih =>
      intro s hs
      obtain ⟨v, hv, hd⟩ := h s (card_pos.1 (by omega))
      have h1 := ih (s.erase v) (by rw [card_erase_of_mem hv, hs, Nat.add_sub_cancel])
      rw [sum_card_filter_adj_erase G hv]
      rw [hs, Nat.add_sub_cancel] at hd
      push_cast at h1 ⊢
      linarith
  have h1 := key _ univ rfl
  have h2 : ∑ v, #{w | G.Adj v w} = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun v _ => by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [h2, card_univ] at h1
  push_cast at h1
  linarith

end Degeneracy

/-- The bound of `TopComb.card_edgeFinset_le_of_exists_card_le` for the intersection graph of a
finite family of sets. -/
theorem ncard_edgeSet_le_of_exists_card_le [Finite ι] (F : ι → Set X) {f : ℕ → ℝ} (h0 : 0 ≤ f 0)
    (h : ∀ s : Finset ι, s.Nonempty →
      ∃ v ∈ s, f (#s - 1) + {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard ≤ f #s) :
    ((intersectionGraph F).edgeSet.ncard : ℝ) ≤ f (Nat.card ι) := by
  classical
  have := Fintype.ofFinite ι
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  refine card_edgeFinset_le_of_exists_card_le _ h0 fun s hs => ?_
  obtain ⟨v, hv, hd⟩ := h s hs
  have heq : #{w ∈ s | (intersectionGraph F).Adj v w} =
      {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard := by
    rw [← Set.ncard_coe_finset, coe_filter]
    simp only [intersectionGraph_adj]
  exact ⟨v, hv, by rwa [heq]⟩

end TopComb
