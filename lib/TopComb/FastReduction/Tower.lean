module

public import TopComb.FastReduction.Sum

/-!
# Fast ordered reduction for compact poset towers

Theorem 25(3) of Dey–Russold in the matrix product cost model.
The work includes the scan through the unreduced second differential
and charges each square product of side b at b to the power ω.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

open TopComb.PersistenceModules TopComb.PosetTowers TopComb.TowerBases
open TopComb.ForestResolution TopComb.TowerWork TopComb.TowerScatter TopComb.TowerEvents
open TopComb.TowerAlgorithm.Elimination

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

universe v

variable [Fintype P] {α : Type v} {V : P → Type u}
    [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α)
    (j : ℕ) (O : Order (degree k T j)) {L : List P}

/-- The degreewise minimal matrix, produced by explicit tiled elimination.
The upper bound uses only calls to square multiplication, pivot probes,
scalar operations and indexed data access. -/
theorem reduction (h : Events.Order Finset.univ L) {ω : ℝ} (hω : 2 < ω) :
    let D := encode T lab
    let N := max 1 D.size
    let B := O.run
    Minimal B.minimal ∧
      (∀ s, (reduce B s).1 = Set.range (B.F.reduce.value s)) ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        (((Events.sweep D L).2 + O.first + O.second F : ℕ) : ℝ) +
          ∑ s, (reduce B s).2.weight ω ≤
            (53 + constant ω) * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  intro D N B
  obtain ⟨_,_,_,_,_,F,hF,hc⟩ := second_matrix k T lab j O h
  refine ⟨O.minimal,retained B,F,hF,?_⟩
  have hg : generators B.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  have hn : 1 ≤ N := le_max_left _ _
  have hu : (((Events.sweep D L).2 + O.first + O.second F : ℕ) : ℝ) ≤
      53 * (N : ℝ)^2 * size P := by exact_mod_cast hc
  linarith only [hu,total_weight B hn hg hω,absorb (t := size P) hn hω.le]

end TopComb.FastReduction
