module

public import TopologicalFLM.FaceCellWords
public import TopologicalFLM.RelabelFaceAlgebra

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

variable {V : Type} [dec : DecidableEq V] {K : AbstractSimplicialComplex V}

/-- The normalization order on the labels pulls back to a linear order on all vertices.
The proof uses the presentation of every singleton even for isolated vertices. -/
theorem inputVertexOrder (e : V → Label) (he : Function.Injective e) (ws : Facets V)
    (full : ∀ a, a ∈ faces ws ↔ a ∈ K) (simple : Simple (labeled e ws)) :
    ∃ ord : LinearOrder V, @OrderedPresentation V ord ws K := by
  have hl : Lists K e (labeled e ws) := ⟨ws,rfl,full⟩
  have pres := presentation_unlabel he ws (presentation_of_lists hl simple)
  obtain ⟨_,vs,hn,ho⟩ := simple
  have all (v : V) : e v ∈ vs := by
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp
      ((full {v}).mpr (K.singleton_mem v))).2)
    have mem : v ∈ u := List.mem_toFinset.mp (eu ▸ Finset.mem_singleton_self _)
    have sub : (u.map e).Sublist vs := (ho _ (List.mem_map_of_mem hu)).2.2 ▸ List.filter_sublist
    exact sub.subset (List.mem_map_of_mem mem)
  let pos (v : V) := vs.idxOf (e v)
  have inj : Function.Injective pos := by
    intro i j eq
    have hi := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all i))
    have hj := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all j))
    have same : (⟨pos i,List.idxOf_lt_length_iff.mpr (all i)⟩ : Fin vs.length) =
        ⟨pos j,List.idxOf_lt_length_iff.mpr (all j)⟩ := Fin.ext eq
    exact he (hi.symm.trans ((congrArg vs.get same).trans hj))
  let ord := LinearOrder.lift' pos inj
  refine ⟨ord,?_⟩
  let : LinearOrder V := ord
  have hd : ord.toDecidableEq = dec := Subsingleton.elim _ _
  refine ⟨pres,?_,?_,?_⟩
  · intro w hw
    rw [show @List.toFinset V ord.toDecidableEq w = @List.toFinset V dec w by rw [hd]]
    apply (full _).mp
    apply Finset.mem_erase.mpr
    refine ⟨?_,List.mem_toFinset.mpr (List.mem_map_of_mem hw)⟩
    intro hem
    have emp := (List.toFinset_eq_empty_iff w).mp hem
    exact (ho _ (List.mem_map_of_mem hw)).1 (by simp [emp])
  · rw [hd];exact full
  · intro w hw
    have sub : (w.map e).Sublist vs := (ho _ (List.mem_map_of_mem hw)).2.2 ▸ List.filter_sublist
    have sorted : vs.Pairwise (fun a b => vs.idxOf a < vs.idxOf b) :=
      List.pairwise_iff_getElem.mpr (by intro i j hi hj hij;simpa only [hn.idxOf_getElem] using hij)
    change w.Pairwise (fun a b => vs.idxOf (e a) < vs.idxOf (e b))
    exact (List.pairwise_map (f := e) (R := fun a b => vs.idxOf a < vs.idxOf b)).mp (sorted.sublist sub)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
