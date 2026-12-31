import RandomThresholds.PruningStateDensity

/-! Genuine retained-state graph connectivity is preserved throughout
mixed pruning histories: cap swaps retain the graph exactly, and every
removed edge in a parallel round has an actual two-edge replacement. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

def actualTriangleGeometry : TriangleGeometry V E F where
  endpoint := X.endpoint
  endpoint_ne e := X.endpoint_ne e
  edge f i := (X.boundary f i).1
  edge_inj f := X.edge_inj f
  corner := X.corner
  corner_inj := X.corner_inj
  cyclic f i := by
    have h := X.cyclic f i
    cases he : (X.boundary f i).2
    · exact Or.inl ⟨by simp [corner,start,he],by simpa [corner,start,he] using h⟩
    · exact Or.inr ⟨by simp [corner,start,he],by simpa [corner,start,he] using h⟩

variable {S T : FaceState X.incident}

theorem state_graph_eq : (stateComplex X S).dartGraph = (actualTriangleGeometry X).graph S.edges := by
  ext a b
  constructor
  · rintro ⟨⟨e,t⟩,hs,hf⟩
    exact ⟨e.1,e.2,by cases t; exact Or.inl ⟨hs,hf⟩; exact Or.inr ⟨hs,hf⟩⟩
  · rintro ⟨e,he,h⟩
    rcases h with h|h
    · exact ⟨(⟨e,he⟩,false),h.1,h.2⟩
    · exact ⟨(⟨e,he⟩,true),h.1,h.2⟩

theorem FreeStep.connected_forward (R : FreeStep S)
    (hconn : (stateComplex X S).GraphConnected) :
    (stateComplex X R.reduced).GraphConnected := by
  intro a b
  obtain ⟨p,hp⟩ := hconn a b
  have h := (stateComplex X S).walk_reachable hp
  rw [state_graph_eq] at h
  clear hp
  have hnew : ((actualTriangleGeometry X).graph R.reduced.edges).Reachable a b := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih =>
      rcases R.graph_shortcut (actualTriangleGeometry X) h with h|⟨t,ht,ht'⟩
      · exact h.reachable.trans ih
      · exact ht.reachable.trans (ht'.reachable.trans ih)
  rw [← state_graph_eq] at hnew
  exact (stateComplex X R.reduced).reachable_dartWalk hnew

theorem StateSwap.connected_forward (R : StateSwap X S T)
    (hconn : (stateComplex X S).GraphConnected) :
    (stateComplex X T).GraphConnected := by
  intro a b
  obtain ⟨p,hp⟩ := hconn a b
  have h := (stateComplex X S).walk_reachable hp
  rw [state_graph_eq,R.sameEdges,← state_graph_eq] at h
  exact (stateComplex X T).reachable_dartWalk h

theorem StateHistory.connected_forward {d : ℕ} (H : StateHistory X S T d)
    (hconn : (stateComplex X S).GraphConnected) :
    (stateComplex X T).GraphConnected := by
  induction H with
  | nil _ => exact hconn
  | free R _ ih => exact ih (R.connected_forward X hconn)
  | swap R _ ih => exact ih (R.connected_forward X hconn)

#print axioms StateHistory.connected_forward
end RandomThresholds.Pruning
