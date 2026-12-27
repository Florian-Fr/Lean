module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic

/-!
# Increasing walks in graphs

A walk in a graph is increasing with respect to a real function `c` on the vertices if `c` increases
strictly in every step. For the graph of a polytope and a linear functional `c` these are the
monotone paths of linear programming.

* `SimpleGraph.Walk.IsIncreasing`, with the criterion `SimpleGraph.Walk.isIncreasing_cons_iff`.
* `SimpleGraph.Walk.IsIncreasing.le`: the value at the end is at least the value at the start.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.2.
-/

@[expose] public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {c : V → ℝ} {u v w : V}

/-- A walk is **increasing** with respect to `c` if `c` increases strictly in every step. -/
def IsIncreasing (c : V → ℝ) (p : G.Walk u v) : Prop := p.support.IsChain fun a b => c a < c b

@[simp] theorem isIncreasing_nil : (nil : G.Walk u u).IsIncreasing c := List.isChain_singleton u

theorem isIncreasing_cons_iff {h : G.Adj u v} {p : G.Walk v w} :
    (cons h p).IsIncreasing c ↔ c u < c v ∧ p.IsIncreasing c := by
  rw [IsIncreasing, support_cons]
  cases p with
  | nil => simp [IsIncreasing]
  | cons h' q => simp [IsIncreasing, support_cons]

theorem IsIncreasing.le {p : G.Walk u v} (hp : p.IsIncreasing c) : c u ≤ c v := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih =>
    rw [isIncreasing_cons_iff] at hp
    exact hp.1.le.trans (ih hp.2)

/-- An increasing walk is a path. -/
theorem IsIncreasing.isPath {p : G.Walk u v} (hp : p.IsIncreasing c) : p.IsPath := by
  have : IsTrans V fun a b => c a < c b := ⟨fun _ _ _ => lt_trans⟩
  exact IsPath.mk' ((List.isChain_iff_pairwise.1 hp).imp fun h h' =>
    h.ne (congrArg c h'))

end SimpleGraph.Walk
