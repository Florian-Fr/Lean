module

public import TopComb.TowerAlgorithm.Systems

/-!
# Presentation and resolution from compact records

Combine the decoding, graph searches, candidate streams, forest
solves and sparse output counts from §4.3 of Dey and Russold.
All occurrences of incoming records are charged, including repeats.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Order

variable [Fintype P] {A : Presentation X} (O : Order A) {n : ℕ}

/-- The traversal and distinct candidate count plus one slot for every
record processed in the full incoming stream. -/
def first := firstCost O.run + O.slots

theorem first_le (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    O.first ≤ 30 * n * size P := by
  exact (Nat.add_le_add (first_bound O.run hn hg) (O.slots_le hg)).trans_eq (by ring)

/-- Work for the additional forest systems and sparse entries of RelRel. -/
def second (L : ∀ s, List (Pivot O.run s)) :=
  ∑ s, Nat.card (O.run.F.chords s) * cost O.run s (L s) +
    nnz O.run.raw.syz O.run.raw.rel O.run.raw.q

theorem second_le (hg : generators A.basis ≤ n) :
    ∃ L : ∀ s, List (Pivot O.run s), (∀ s, Solves O.run s (L s)) ∧
      O.second L ≤ 12 * n^2 * TowerSize.edges P := by
  let B := O.run
  have hb : generators B.basis ≤ n := hg
  choose L hL hc using tree_solver B
  refine ⟨L,hL,?_⟩
  have hh (s : P) : Nat.card (B.F.chords s) * cost B s (L s) ≤
      TowerSize.incoming s * (10 * n^2) := by
    have hu := B.F.chords_bound B.R.graded s (B.graphic.1.2.1 s)
    rw [← generators_eq B.graphic] at hu
    exact (Nat.mul_le_mul (hu.trans (Nat.mul_le_mul_left _ hb))
      ((hc s).trans (Nat.mul_le_mul_left _ hb))).trans_eq (by ring)
  refine (Nat.add_le_add (Finset.sum_le_sum fun s _ => hh s) (second_write B hb)).trans_eq ?_
  rw [← Finset.sum_mul,TowerSize.sum_incoming]
  ring

end Order

universe v

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

variable (O : Order (degree k T j)) {L : List P}

/-- The presentation part of Theorem 25, including the compact input pass. -/
theorem first_matrix (hl : Events.Order Finset.univ L) {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    let D := encode T lab
    Walked O.run ∧ (∀ s, Tested O.run s) ∧ Minimal O.run.minimal ∧
      Nat.card O.run.raw.rel.Labels ≤ D.size * Nat.card P ∧
      (Events.sweep D L).2 + O.first ≤
        (Events.factor (d+1) + 30) * max 1 D.size * size P := by
  intro D
  have hg := degree_le k T lab j
  refine ⟨O.walked,fun s => O.tests s,O.minimal,
    O.run.bounds.1.trans (Nat.mul_le_mul_right _ hg),?_⟩
  rw [Events.sweep_eq]
  exact (Nat.add_le_add (Events.fixed_dimension T lab hl hd)
    (O.first_le (le_max_left _ _) (hg.trans (le_max_right _ _)))).trans_eq (by unfold D; ring)

/-- With RelRel, the charge is quadratic even without a dimension ceiling. -/
theorem second_matrix (hl : Events.Order Finset.univ L) :
    let D := encode T lab
    let N := max 1 D.size
    let B := O.run
    Walked B ∧ Exact B.raw.q B.raw.p ∧ Exact B.raw.p B.raw.α ∧
      Nat.card B.raw.rel.Labels ≤ D.size * Nat.card P ∧
      Nat.card B.raw.syz.Labels ≤ D.size * TowerSize.edges P ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        (Events.sweep D L).2 + O.first + O.second F ≤ 53 * N^2 * size P := by
  intro D N B
  have hg := degree_le k T lab j
  have hn : D.size ≤ N := le_max_right _ _
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) N
  obtain ⟨F,hF,hf⟩ := O.second_le (hg.trans hn)
  refine ⟨O.walked,B.raw.second,B.raw.first,B.bounds.1.trans (Nat.mul_le_mul_right _ hg),
    B.bounds.2.trans (Nat.mul_le_mul_right _ hg),F,hF,?_⟩
  rw [Events.sweep_eq]
  have h₁ := O.first_le ((le_max_left 1 D.size).trans h₂) (hg.trans (hn.trans h₂))
  have h₃ := hf.trans (Nat.mul_le_mul_left _ (show TowerSize.edges P ≤ size P from
    Nat.le_add_left _ _))
  exact (Nat.add_le_add (Nat.add_le_add (Events.all_dimensions T lab hl) h₁)
    h₃).trans_eq (by unfold N D; ring)

end TopComb.TowerAlgorithm
