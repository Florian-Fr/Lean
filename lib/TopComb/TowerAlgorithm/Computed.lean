module

public import TopComb.TowerAlgorithm.Principal

/-!
# A concrete Reduce computation for every grade

The pivot procedure computes the minimal second matrix of Theorem 51.
The bound here includes the operations in the elementary elimination.
The separate power-charge calculation applies to the faster dense
reductions discussed in §4.3 of arXiv:2505.08755.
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

namespace Elimination

variable [Fintype P] (A : Presentation X)

theorem sum_bound {N : ℕ} (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    ∑ s, workAt A s ≤ 6 * N^3 * (size P)^4 := by
  refine (Finset.sum_le_sum fun s _ => step_bound A s hn hg).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  have h : Nat.card P ≤ size P := Nat.le_add_right _ _
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem overhead (N t : ℕ) : N^2 * t ≤ N^3 * t^4 := by
  have h : N^2 ≤ N^3 := by
    by_cases hz : N = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide)
  exact Nat.mul_le_mul h (Nat.le_self_pow (by decide) _)

end Elimination

universe v

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Fintype P] (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

variable (O : Order (degree k T j))

/-- Run Reduce on each principal matrix. The exact output index set
and a cubic elimination bound are obtained from the same computation. -/
theorem computed {L : List P} (h : Events.Order Finset.univ L) :
    let D := encode T lab
    let N := max 1 D.size
    let B := O.run
    Minimal B.minimal ∧
      (∀ s, (Elimination.current B s).kept = Set.range (B.F.reduce.value s)) ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        (Events.sweep D L).2 + O.first + O.second F + ∑ s, Elimination.workAt B s ≤
          59 * N^3 * (size P)^4 := by
  intro D N B
  obtain ⟨_,_,_,_,_,F,hF,hc⟩ := second_matrix k T lab j O h
  refine ⟨O.minimal,Elimination.selected B,F,hF,?_⟩
  have hg : generators B.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  have h₁ := Elimination.sum_bound B (show 1 ≤ N from le_max_left _ _) hg
  have h₂ := Elimination.overhead N (size P)
  change _ ≤ 53 * N^2 * size P at hc
  exact (Nat.add_le_add hc h₁).trans (by linarith only [h₂])

end TopComb.TowerAlgorithm
