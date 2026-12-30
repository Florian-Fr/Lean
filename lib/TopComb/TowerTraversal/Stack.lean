module

public import TopComb.TowerTraversal.Adjacency

/-!
# Depth-first traversal with a work budget

Seeds enumerate all vertices, including isolated ones. Each discovery
records a label and prepends the entire adjacency list. The number of
pending records plus the unexamined incidences decreases by exactly one
on every pop.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {V E : Type u}

/-- Current traversal tables and pending records. -/
structure State (V E : Type u) where
  /-- Unexamined vertex seeds. -/
  seeds : List V
  /-- Pending incidence records for the current component. -/
  stack : List (E × V)
  /-- Current component root. -/
  root : V
  /-- Visited vertices. -/
  seen : Set V
  /-- Saved component identifiers. -/
  label : V → V
  /-- Accepted edge labels. -/
  kept : Set E

namespace State

variable (B : Buckets V E) (q : State V E)

/-- Replace the work lists, leaving the other tables alone. -/
def rest (s : List V) (t : List (E × V)) := {q with seeds := s, stack := t}

/-- Initialize the color of a new vertex and prepend its outgoing records. -/
def visit (x r : V) (K : Set E) :=
  {q with
    stack := B x ++ q.stack
    root := r
    seen := insert x q.seen
    label := Function.update q.label x r
    kept := K}

/-- Repeated requests for a vertex already marked need only a table test. -/
def offer (x r : V) (K : Set E) :=
  if x ∈ q.seen then q else q.visit B x r K

/-- One pop from the incidence stack or, if empty, the seed list. -/
def step :=
  match q.stack with
  | (e,x) :: t => (q.rest q.seeds t).offer B x q.root (insert e q.kept)
  | [] => match q.seeds with
    | x :: s => (q.rest s []).offer B x x q.kept
    | [] => q

/-- Iterate a fixed number of steps. -/
def run : ℕ → State V E → State V E
  | 0, s => s
  | n+1, s => run n (s.step B)

variable [Fintype V]

/-- Latent adjacency records at vertices yet to be discovered. -/
def latent (U : Set V) := ∑ x, if x ∈ U then 0 else (B x).length

/-- Total unprocessed records, including future expansions. -/
def budget := q.seeds.length + q.stack.length + latent B q.seen

theorem latent_visit (x : V) (hx : x ∉ q.seen) :
    latent B q.seen = latent B (insert x q.seen) + (B x).length := by
  have h (y : V) : (if y ∈ q.seen then 0 else (B y).length) =
      (if y ∈ insert x q.seen then 0 else (B y).length) +
      (if y = x then (B y).length else 0) := by
    by_cases hy : y = x
    · subst y
      simp [hx]
    simp [hy]
  simp [latent,h,Finset.sum_add_distrib]

theorem budget_offer (x r : V) (K : Set E) :
    (q.offer B x r K).budget B = q.budget B := by
  unfold offer
  split
  · rfl
  · rename_i h
    simp only [visit,budget,List.length_append,latent_visit B q x h]
    omega

theorem budget_step :
    (q.step B).budget B = q.budget B - if q.stack = [] ∧ q.seeds = [] then 0 else 1 := by
  unfold step
  split
  · rename_i e x t he
    rw [budget_offer]
    simp only [budget,rest,he,List.length_cons,List.cons_ne_nil,false_and,ite_false]
    omega
  rename_i he
  split
  · rename_i x t ht
    rw [budget_offer]
    simp only [budget,rest,he,ht,List.length_cons,List.cons_ne_nil,and_false,ite_false]
    omega
  · simp_all

end State

end TopComb.TowerTraversal
