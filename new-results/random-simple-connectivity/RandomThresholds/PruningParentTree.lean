import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Function.Iterate

/-! An actual rooted parent graph is a tree if each nonroot vertex
has exactly one depth-decreasing parent. The proof shows every parent
edge is a bridge using its descendant cut. -/
namespace RandomThresholds.Pruning

open SimpleGraph

variable {V : Type*}

structure RootedParent (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  root_depth : depth root = 0
  depth_zero : ∀ x, depth x = 0 → x = root
  root_parent : parent root = root
  decreases : ∀ x, 0 < depth x → depth (parent x) < depth x

variable (R : RootedParent V)

def RootedParent.graph : SimpleGraph V where
  Adj x y := (R.parent x = y ∧ 0 < R.depth x) ∨ (R.parent y = x ∧ 0 < R.depth y)
  symm := ⟨fun {_x _y} h => h.symm⟩
  loopless := ⟨fun x h => by
    have hh : R.parent x = x ∧ 0 < R.depth x := h.elim id id
    have hd := R.decreases x hh.2
    rw [hh.1] at hd
    exact (Nat.lt_irrefl _) hd⟩

theorem RootedParent.parent_adj {x : V} (h : 0 < R.depth x) :
    R.graph.Adj x (R.parent x) := Or.inl ⟨rfl,h⟩

/-- Every vertex reaches the root along parent edges. -/
theorem RootedParent.reachable_root (x : V) : R.graph.Reachable x R.root := by
  induction n : R.depth x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx : R.depth x = 0
    · rw [R.depth_zero x hx]
    · have hp : 0 < R.depth x := Nat.pos_of_ne_zero hx
      exact (R.parent_adj hp).reachable.trans
        (ih (R.depth (R.parent x)) (n ▸ R.decreases x hp) (R.parent x) rfl)

theorem RootedParent.graph_connected : R.graph.Connected := by
  let _ : Nonempty V := ⟨R.root⟩
  exact ⟨fun x y => (R.reachable_root x).trans (R.reachable_root y).symm⟩

/-- The descendants of v are exactly those whose iterated parent is v. -/
def RootedParent.Desc (v x : V) : Prop := ∃ n : ℕ, R.parent^[n] x = v

theorem RootedParent.desc_self (v : V) : R.Desc v v := ⟨0,rfl⟩

theorem RootedParent.depth_parent_le (x : V) : R.depth (R.parent x) ≤ R.depth x := by
  by_cases hx : 0 < R.depth x
  · exact (R.decreases x hx).le
  · have hr := R.depth_zero x (by omega)
    rw [hr,R.root_parent]

theorem RootedParent.depth_iterate_le (x : V) (n : ℕ) :
    R.depth (R.parent^[n] x) ≤ R.depth x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (R.depth_parent_le _).trans ih

theorem RootedParent.parent_not_desc {v : V} (hv : 0 < R.depth v) :
    ¬ R.Desc v (R.parent v) := by
  rintro ⟨n,hn⟩
  have h := R.depth_iterate_le (R.parent v) n
  rw [hn] at h
  exact (Nat.not_lt_of_ge h) (R.decreases v hv)

theorem RootedParent.desc_parent_iff_of_ne {v x : V} (hx : x ≠ v) :
    R.Desc v (R.parent x) ↔ R.Desc v x := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by simpa [Function.iterate_succ_apply] using h⟩
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact False.elim (hx (by simpa using h))
    | succ n => exact ⟨n,by simpa [Function.iterate_succ_apply] using h⟩

/-- Every other parent edge stays on one side of the descendant cut of v. -/
theorem RootedParent.desc_eq_of_deleted_adj (v : V) {x y : V}
    (h : (R.graph.deleteEdges {s(v,R.parent v)}).Adj x y) :
    R.Desc v x ↔ R.Desc v y := by
  obtain ⟨h,he⟩ := deleteEdges_adj.mp h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · have hn : x ≠ v := fun h => he (Set.mem_singleton_iff.mpr (by rw [h]))
    exact (R.desc_parent_iff_of_ne hn).symm
  · have hn : y ≠ v := fun h => he (Set.mem_singleton_iff.mpr
      (by rw [h,Sym2.eq_swap]))
    exact R.desc_parent_iff_of_ne hn

theorem RootedParent.desc_eq_of_deleted_walk (v : V) {x y : V}
    (p : (R.graph.deleteEdges {s(v,R.parent v)}).Walk x y) :
    R.Desc v x ↔ R.Desc v y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (R.desc_eq_of_deleted_adj v e).trans ih

theorem RootedParent.parent_bridge {v : V} (hv : 0 < R.depth v) :
    R.graph.IsBridge s(v,R.parent v) := by
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  exact R.parent_not_desc hv ((R.desc_eq_of_deleted_walk v p).mp (R.desc_self v))

theorem RootedParent.graph_acyclic : R.graph.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y h
  rcases h with ⟨rfl,hx⟩|⟨rfl,hy⟩
  · exact R.parent_bridge hx
  · rw [Sym2.eq_swap]
    exact R.parent_bridge hy

theorem RootedParent.graph_isTree : R.graph.IsTree :=
  ⟨R.graph_connected,R.graph_acyclic⟩

#print axioms RootedParent.reachable_root
#print axioms RootedParent.parent_bridge
#print axioms RootedParent.graph_isTree

end RandomThresholds.Pruning
