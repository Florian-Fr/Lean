import RandomThresholds.Pruning
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The actual dual-graph breadth-first schedule. The disk topology supplies
connectedness of its internal-edge dual graph; no schedule is assumed. -/
namespace RandomThresholds.Pruning

variable {F E : Type*}

/-- The dual graph consisting of exclusive shared edges, so each adjacency
certifies an available pivot whose only two incident faces are its ends. -/
def exclusiveDual (inc : E → F → Prop) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ e : E, ∀ x : F, inc e x ↔ x = f ∨ x = g
  symm := ⟨fun {_f _g} h => ⟨h.1.symm, h.2.imp fun _ he x => (he x).trans or_comm⟩⟩
  loopless := ⟨fun _f h => h.1 rfl⟩

theorem exists_adj_closer_of_pos_dist (G : SimpleGraph F)
    (hc : G.Connected) {f r : F} (hpos : 0 < G.dist f r) :
    ∃ g : F, G.Adj f g ∧ G.dist g r < G.dist f r := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist f r
  cases p with
  | nil => simp at hpos
  | cons h q =>
    exact ⟨_,h,lt_of_le_of_lt (G.dist_le q) (by simp [← hp])⟩

/-- Construct a breadth-first collapse schedule with a specified deleted root.
Every depth is the graph distance to the root; when the face type is finite,
this implies at most its cardinality minus one layers. -/
noncomputable def scheduleOfConnectedDual (inc : E → F → Prop)
    (hc : (exclusiveDual inc).Connected) (root : F) [Nonempty E] :
    DiskSchedule inc := by
  classical
  let G := exclusiveDual inc
  let h (f : F) (hf : 0 < G.dist f root) :=
    exists_adj_closer_of_pos_dist G hc hf
  let par (f : F) : F := if hf : 0 < G.dist f root then (h f hf).choose else root
  have hadj (f : F) (hf : 0 < G.dist f root) : G.Adj f (par f) := by
    dsimp [par]
    rw [dite_eq_left hf]
    exact (h f hf).choose_spec.1
  let piv (f : F) : E :=
    if hf : 0 < G.dist f root then (hadj f hf).2.choose else Classical.choice inferInstance
  exact {
    depth := fun f => G.dist f root
    parent := par
    pivot := piv
    parent_earlier := by
      intro f hf
      dsimp [par]
      rw [dite_eq_left hf]
      exact (h f hf).choose_spec.2
    pivot_inc := by
      intro f hf g
      dsimp [piv]
      rw [dite_eq_left hf]
      exact (hadj f hf).2.choose_spec g
  }

theorem scheduleOfConnectedDual_depth (inc : E → F → Prop)
    (hc : (exclusiveDual inc).Connected) (root f : F) [Nonempty E] :
    (scheduleOfConnectedDual inc hc root).depth f = (exclusiveDual inc).dist f root := rfl

theorem scheduleOfConnectedDual_depth_zero_iff (inc : E → F → Prop)
    (hc : (exclusiveDual inc).Connected) (root f : F) [Nonempty E] :
    (scheduleOfConnectedDual inc hc root).depth f = 0 ↔ f = root := by
  rw [scheduleOfConnectedDual_depth, hc.dist_eq_zero_iff]

theorem scheduleOfConnectedDual_depth_lt_card (inc : E → F → Prop)
    (hc : (exclusiveDual inc).Connected) (root f : F) [Nonempty E] [Finite F] :
    (scheduleOfConnectedDual inc hc root).depth f < Nat.card F := by
  obtain ⟨p,hp,hd⟩ := hc.exists_path_of_dist f root
  rw [scheduleOfConnectedDual_depth, ← hd]
  exact hp.length_lt_natCard

#print axioms exists_adj_closer_of_pos_dist
#print axioms scheduleOfConnectedDual
#print axioms scheduleOfConnectedDual_depth_zero_iff
#print axioms scheduleOfConnectedDual_depth_lt_card

end RandomThresholds.Pruning
