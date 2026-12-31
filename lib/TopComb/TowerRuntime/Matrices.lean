module

public import TopComb.TowerRuntime.Schedule
public import TopComb.TowerStorage.Costs

/-!
# The two presentation bounds with indexed decoding and ordering

Theorem 25(1–2) of Dey and Russold. The Hasse arcs are supplied
in arbitrary order. The procedure builds both adjacency tables,
computes a linear extension and scans the incoming lists once.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder TopComb.TowerStorage
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P]

variable [Fintype P] (D : Hasse P) {α : Type v} {V : P → Type u}
    [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k : Type) [Field k] [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)

/-- Additional costs through the first two matrices. -/
def overhead := setup D + emit D (degree k T j) + addressWork T lab

theorem overhead_le :
    overhead D k T lab j ≤ 56 * (max 1 (encode T lab).size)^2 * size P := by
  let N := max 1 (encode T lab).size
  have hn : 1 ≤ N := le_max_left _ _
  have hg : generators (degree k T j).basis ≤ N :=
    (degree_le k T lab j).trans (le_max_right _ _)
  have h := prepare_le D _ hn hg
  have hh := h.trans (Nat.mul_le_mul_right (size P) (Nat.mul_le_mul_left 26
    (Nat.le_self_pow (by decide : 2 ≠ 0) N)))
  exact (Nat.add_le_add hh (address_bound T lab)).trans_eq (by unfold N; ring)

/-- The first matrix, including the active record and event dictionary costs. -/
theorem presentation {d : ℕ}
    (hd : ∀ s (σ : Finset (V s)), σ ∈ T.K s → σ.card ≤ d+1) :
    let E := encode T lab
    let O := streams D (degree k T j)
    Walked O.run ∧ (∀ s, Tested O.run s) ∧ Minimal O.run.minimal ∧
      Nat.card O.run.raw.rel.Labels ≤ E.size * Nat.card P ∧
      overhead D k T lab j + ((Events.sweep E (sort D).1).2 + O.first) ≤
        (Events.factor (d+1) + 2 * slot (d+1) + 56) * max 1 E.size * size P := by
  intro E O
  obtain ⟨hw,ht,hm,hl,h⟩ := first_matrix k T lab j O (sort_order D) hd
  have he := prepare_le D (degree k T j) (le_max_left 1 E.size)
    ((degree_le k T lab j).trans (le_max_right _ _))
  refine ⟨hw,ht,hm,hl,?_⟩
  exact (Nat.add_le_add (Nat.add_le_add he (address_fixed T lab hd))
    h).trans_eq (by unfold E; ring)

/-- The second matrix before reduction, with explicit orders and charge. -/
theorem resolution :
    let E := encode T lab
    let O := streams D (degree k T j)
    let B := O.run
    Walked B ∧ Exact B.raw.q B.raw.p ∧ Exact B.raw.p B.raw.α ∧
      Nat.card B.raw.rel.Labels ≤ E.size * Nat.card P ∧
      Nat.card B.raw.syz.Labels ≤ E.size * TowerSize.edges P ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        overhead D k T lab j + ((Events.sweep E (sort D).1).2 + O.first + O.second F) ≤
          109 * (max 1 E.size)^2 * size P := by
  intro E O B
  obtain ⟨hw,hq,hp,hr,hs,F,hF,h⟩ := second_matrix k T lab j O (sort_order D)
  exact ⟨hw,hq,hp,hr,hs,F,hF,(Nat.add_le_add (overhead_le D k T lab j)
    h).trans_eq (by unfold E; ring)⟩

end TopComb.TowerRuntime
