module

public import TopComb.TowerRuntime.Records
public import TopComb.TowerOrder.Main

/-!
# Grade and record order costs for PiRep

Transpose once, charging two array initializations per grade and two
operations to read and swap each arc in addition to the edge scan.
For each degree, charge one adjacency access per node, two reads per
parent and three operations per record to read, pair and emit it.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable [Fintype P] (D : Hasse P)

/-- Both tables and the topological ordering. -/
def setup :=
  (sort D).2 + 2 * Nat.card P + 2 * D.arcs.length + (incoming D).work

theorem setup_eq :
    setup D = 11 * Nat.card P + 21 * TowerSize.edges P := by
  rw [setup,(sort_spec D).2,incoming,build_work,List.length_map,D.length]
  omega

theorem setup_le : setup D ≤ 21 * size P := by
  rw [setup_eq,size]
  omega

theorem total_parents :
    ∑ s, (parents D s).length = TowerSize.edges P := by
  simp only [parents,List.length_attachWith,incoming]
  rw [(build_total _).1,List.length_map,D.length]

/-- Work of emitting the lists for a single degree. -/
def emit (A : Presentation X) :=
  Nat.card P + 2 * (∑ s, (parents D s).length) + 3 * (streams D A).slots

variable (A : Presentation X) {n : ℕ}

theorem emit_le (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    emit D A ≤ 5 * n * size P := by
  rw [emit,total_parents]
  have h : Nat.card P + 2 * TowerSize.edges P ≤ 2 * size P := by
    unfold size
    omega
  have he := (streams D A).slots_le hg
  exact (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ (show 2 ≤ 2*n by omega)))
    (Nat.mul_le_mul_left 3 he)).trans_eq (by ring)

theorem prepare_le (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    setup D + emit D A ≤ 26 * n * size P :=
  (Nat.add_le_add ((setup_le D).trans (Nat.mul_le_mul_right _
    (show 21 ≤ 21*n by omega))) (emit_le D A hn hg)).trans_eq (by ring)

end TopComb.TowerRuntime
