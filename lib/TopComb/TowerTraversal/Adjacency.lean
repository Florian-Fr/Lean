module

public import TopComb.TowerWork.Table

/-!
# Adjacency lists from labeled incidence columns

A pair of pushes stores both orientations of each edge. Parallel edges,
loops and repeated edge labels need no special cases for traversal.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {V E : Type u}

/-- A bucket for each vertex. -/
abbrev Buckets (V E : Type u) := V → List (E × V)

/-- Insert one directed incidence in the adjacency list of its initial vertex. -/
def push (B : Buckets V E) (x : V) (e : E) (y : V) : Buckets V E :=
  Function.update B x ((e,y) :: B x)

theorem mem_push (B : Buckets V E) (a b x y : V) (d e : E) :
    (e,y) ∈ push B a d b x ↔ a = x ∧ d = e ∧ b = y ∨ (e,y) ∈ B x := by
  by_cases h : a = x
  · subst x
    simp [push,eq_comm]
  simp [push,h,Ne.symm h]

/-- Build the graph by two pushes for each record in the input. -/
def buckets (a b : E → V) : List E → Buckets V E
  | [] => fun _ => []
  | e :: l => push (push (buckets a b l) (a e) e (b e)) (b e) e (a e)

theorem mem_buckets (a b : E → V) (l : List E) (x y : V) (e : E) :
    (e,y) ∈ buckets a b l x ↔
      e ∈ l ∧ (a e = x ∧ b e = y ∨ b e = x ∧ a e = y) := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    rw [buckets,mem_push,mem_push,ih,List.mem_cons]
    by_cases h : d = e
    · subst d
      simp only [true_and,eq_self,true_or]
      tauto
    simp [h,Ne.symm h]

variable [Fintype V]

/-- Total number of directed incidence records. -/
def volume (B : Buckets V E) : ℕ := ∑ x, (B x).length

theorem volume_push (B : Buckets V E) (a b : V) (e : E) :
    volume (push B a e b) = volume B + 1 := by
  have h (x : V) : (push B a e b x).length =
      (B x).length + if x = a then 1 else 0 := by
    by_cases hx : x = a <;> simp [push,hx]
  simp [volume,h,Finset.sum_add_distrib]

theorem volume_buckets (a b : E → V) (l : List E) :
    volume (buckets a b l) = 2 * l.length := by
  induction l with
  | nil => simp [buckets,volume]
  | cons d l ih =>
    rw [buckets,volume_push,volume_push,ih,List.length_cons]
    omega

end TopComb.TowerTraversal
