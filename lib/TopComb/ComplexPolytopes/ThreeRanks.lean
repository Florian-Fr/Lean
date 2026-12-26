module

public import TopComb.PosetHomology.RankSelection

/-!
# The numbers of the chains of a poset with three ranks

* `TopComb.ComplexPolytopes.reducedEulerChar_of_three_ranks`: the reduced Euler characteristic of a
  finite poset with a strictly monotone rank function with the values `1`, `2`, `3`, expressed by
  the numbers of the elements, of the pairs `a < b` and of the triples `a < b < c`.
-/

@[expose] public section

open Finset

namespace TopComb.ComplexPolytopes

variable {P : Type*} [PartialOrder P] {r : P → ℕ}

/-- The chains `a < b` with prescribed ranks. -/
abbrev PairChain (r : P → ℕ) (i j : ℕ) : Type _ :=
  {p : P × P // p.1 < p.2 ∧ r p.1 = i ∧ r p.2 = j}

/-- The chains `a < b < c` with prescribed ranks. -/
abbrev TripleChain (r : P → ℕ) (i j k : ℕ) : Type _ :=
  {p : PairChain r i j × P // p.1.1.2 < p.2 ∧ r p.2 = k}

theorem lt_of_rank_lt (hr : StrictMono r) {T : Finset ℕ} {s : Finset P} (hs : s ∈ rankChains r T)
    {a b : P} (ha : a ∈ s) (hb : b ∈ s) (h : r a < r b) : a < b := by
  rcases hs.1 a ha b hb with h' | h'
  · exact h'.lt_of_ne fun h' => h.ne (congrArg r h')
  · exact absurd h (hr.monotone h').not_gt

theorem eq_of_rank_eq (hr : StrictMono r) {T : Finset ℕ} {s : Finset P} (hs : s ∈ rankChains r T)
    {a b : P} (ha : a ∈ s) (hb : b ∈ s) (h : r a = r b) : a = b := by
  rcases hs.1 a ha b hb with h' | h'
  · exact h'.eq_of_not_lt fun h' => (hr h').ne h
  · exact (h'.eq_of_not_lt fun h' => (hr h').ne h.symm).symm

theorem ncard_rankChains_one (hr : StrictMono r) (i : ℕ) :
    (rankChains r {i}).ncard = Nat.card {a : P // r a = i} := by
  classical
  let F (a : {a : P // r a = i}) : rankChains r {i} :=
    ⟨{a.1}, by simp, by rw [image_singleton, a.2]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun a b h => ?_, ?_⟩)).symm
  · exact Subtype.ext (singleton_injective (congrArg Subtype.val h))
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha, hai⟩ := mem_image.1 (hs.2.symm.subset (mem_singleton_self i))
    refine ⟨⟨a, hai⟩, Subtype.ext (Subset.antisymm (singleton_subset_iff.2 ha) fun x hx => ?_)⟩
    have h := hs.2.subset (mem_image_of_mem r hx)
    exact mem_singleton.2 (eq_of_rank_eq hr hs hx ha ((mem_singleton.1 h).trans hai.symm))

theorem ncard_rankChains_two (hr : StrictMono r) {i j : ℕ} (hij : i < j) :
    (rankChains r {i, j}).ncard = Nat.card (PairChain r i j) := by
  classical
  let F (p : PairChain r i j) : rankChains r {i, j} :=
    ⟨{p.1.1, p.1.2}, by simp [p.2.1.le], by rw [image_insert, image_singleton, p.2.2.1, p.2.2.2]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun p q h => ?_, ?_⟩)).symm
  · have h' : ({p.1.1, p.1.2} : Finset P) = {q.1.1, q.1.2} := congrArg Subtype.val h
    have hp : ({p.1.1, p.1.2} : Finset P) ∈ rankChains r {i, j} := (F p).2
    refine Subtype.ext (Prod.ext (eq_of_rank_eq hr hp (by simp) (by simp [h']) ?_)
      (eq_of_rank_eq hr hp (by simp) (by simp [h']) ?_))
    · rw [p.2.2.1, q.2.2.1]
    · rw [p.2.2.2, q.2.2.2]
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha, hai⟩ := mem_image.1 (hs.2.symm.subset (by simp : i ∈ ({i, j} : Finset ℕ)))
    obtain ⟨b, hb, hbj⟩ := mem_image.1 (hs.2.symm.subset (by simp : j ∈ ({i, j} : Finset ℕ)))
    refine ⟨⟨(a, b), lt_of_rank_lt hr hs ha hb (hai.symm ▸ hbj.symm ▸ hij), hai, hbj⟩, Subtype.ext
      (Subset.antisymm (by simp [F, insert_subset_iff, ha, hb]) fun x hx => ?_)⟩
    have h := hs.2.subset (mem_image_of_mem r hx)
    simp only [mem_insert, mem_singleton] at h
    refine mem_insert.2 (h.imp (fun h => ?_) fun h => mem_singleton.2 ?_)
    · exact eq_of_rank_eq hr hs hx ha (h.trans hai.symm)
    · exact eq_of_rank_eq hr hs hx hb (h.trans hbj.symm)

theorem ncard_rankChains_three (hr : StrictMono r) {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    (rankChains r {i, j, k}).ncard = Nat.card (TripleChain r i j k) := by
  classical
  let F (p : TripleChain r i j k) : rankChains r {i, j, k} :=
    ⟨{p.1.1.1.1, p.1.1.1.2, p.1.2}, by
      simp [p.1.1.2.1.le, p.2.1.le, p.1.1.2.1.le.trans p.2.1.le], by
      rw [image_insert, image_insert, image_singleton, p.1.1.2.2.1, p.1.1.2.2.2, p.2.2]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun p q h => ?_, ?_⟩)).symm
  · have h' : ({p.1.1.1.1, p.1.1.1.2, p.1.2} : Finset P) = {q.1.1.1.1, q.1.1.1.2, q.1.2} :=
      congrArg Subtype.val h
    have hp : ({p.1.1.1.1, p.1.1.1.2, p.1.2} : Finset P) ∈ rankChains r {i, j, k} := (F p).2
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (eq_of_rank_eq hr hp (by simp) (by simp [h']) ?_)
      (eq_of_rank_eq hr hp (by simp) (by simp [h']) ?_)))
      (eq_of_rank_eq hr hp (by simp) (by simp [h']) ?_))
    · rw [p.1.1.2.2.1, q.1.1.2.2.1]
    · rw [p.1.1.2.2.2, q.1.1.2.2.2]
    · rw [p.2.2, q.2.2]
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha, hai⟩ := mem_image.1 (hs.2.symm.subset (by simp : i ∈ ({i, j, k} : Finset ℕ)))
    obtain ⟨b, hb, hbj⟩ := mem_image.1 (hs.2.symm.subset (by simp : j ∈ ({i, j, k} : Finset ℕ)))
    obtain ⟨c, hc, hck⟩ := mem_image.1 (hs.2.symm.subset (by simp : k ∈ ({i, j, k} : Finset ℕ)))
    refine ⟨⟨(⟨(a, b), lt_of_rank_lt hr hs ha hb (hai.symm ▸ hbj.symm ▸ hij), hai, hbj⟩, c),
      lt_of_rank_lt hr hs hb hc (hbj.symm ▸ hck.symm ▸ hjk), hck⟩, Subtype.ext
      (Subset.antisymm (by simp [F, insert_subset_iff, ha, hb, hc]) fun x hx => ?_)⟩
    have h := hs.2.subset (mem_image_of_mem r hx)
    simp only [mem_insert, mem_singleton] at h
    refine mem_insert.2 (h.imp (fun h => ?_) fun h => mem_insert.2 (h.imp (fun h => ?_) fun h =>
      mem_singleton.2 ?_))
    · exact eq_of_rank_eq hr hs hx ha (h.trans hai.symm)
    · exact eq_of_rank_eq hr hs hx hb (h.trans hbj.symm)
    · exact eq_of_rank_eq hr hs hx hc (h.trans hck.symm)

/-- **The Euler characteristic of a poset with three ranks** from the numbers of its chains. -/
theorem reducedEulerChar_of_three_ranks [Finite P] (hr : StrictMono r)
    (hS : ∀ p, r p ∈ ({1, 2, 3} : Finset ℕ)) :
    (TauCeti.AbstractSimplicialComplex.orderComplex P).reducedEulerChar =
      (Nat.card {a // r a = 1} + Nat.card {a // r a = 2} + Nat.card {a // r a = 3} : ℤ) -
      (Nat.card (PairChain r 1 2) + Nat.card (PairChain r 1 3) + Nat.card (PairChain r 2 3)) +
      Nat.card (TripleChain r 1 2 3) - 1 := by
  have h := reducedEulerChar_eq_sum_rankChains hr hS
  have h₀ : (rankChains r ∅).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨∅, Set.eq_singleton_iff_unique_mem.2 ⟨by simp [rankChains], fun s hs => ?_⟩⟩
    exact image_eq_empty.1 hs.2
  have hp : ({1, 2, 3} : Finset ℕ).powerset =
      {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} := by decide
  rw [hp] at h
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, h₀, ncard_rankChains_one hr, ncard_rankChains_one hr,
    ncard_rankChains_one hr, ncard_rankChains_two hr (by decide),
    ncard_rankChains_two hr (by decide), ncard_rankChains_two hr (by decide),
    ncard_rankChains_three hr (by decide) (by decide)] at h
  simp only [card_empty, card_singleton, show ({1, 2} : Finset ℕ).card = 2 from rfl,
    show ({1, 3} : Finset ℕ).card = 2 from rfl, show ({2, 3} : Finset ℕ).card = 2 from rfl,
    show ({1, 2, 3} : Finset ℕ).card = 3 from rfl] at h
  push_cast at h
  linear_combination -h

end TopComb.ComplexPolytopes
