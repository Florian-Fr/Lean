module

public import TopologicalFLM.FaceCupClasses
public import TopologicalFLM.NormalFaces

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
variable {A V : Type} [DecidableEq A] [DecidableEq V]

theorem sorted_sublist {v vs : List A} (h : v.Sublist vs) (hn : vs.Nodup) : sortedFace vs v = v := by
  induction h with
  | slnil => rfl
  | @cons v vs x h ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have hv : x ∉ v := fun k => hx (h.subset k)
    simpa [sortedFace,hv] using ih hs
  | @cons_cons v vs x _ ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    simp only [sortedFace,List.filter_cons,List.mem_cons_self,decide_true,ite_true]
    congr 1
    refine (List.filter_congr ?_).trans (ih hs)
    intro y hy
    have hn : y ≠ x := fun e => hx (e ▸ hy)
    simp [hn]

/-- The normalized full-face input used by the facet reduction satisfies the face-table hypotheses. -/
theorem presentation_of_lists {K : AbstractSimplicialComplex V} {e : V → Label} {fs : Raw}
    (hl : Lists K e fs) (hs : Simple fs) : Presentation fs := by
  obtain ⟨ws,rfl,hw⟩ := hl
  obtain ⟨hu,vs,hn,ho⟩ := hs
  refine ⟨List.Nodup.of_map _ hu,?_⟩
  intro w hh v hv hne
  obtain ⟨s,hsm,rfl⟩ := List.mem_map.mp hh
  obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hv
  have htne : t ≠ [] := fun et => hne (by simp [et])
  have hsne : s.toFinset ≠ ∅ := by
    intro hzero
    have es := (List.toFinset_eq_empty_iff s).mp hzero
    exact htne (by simpa [es] using ht)
  have hsK := (hw s.toFinset).mp (show s.toFinset ∈ faces ws from by simp [faces,hsne];exact ⟨s,hsm,rfl⟩)
  have htn : t.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => htne ((List.toFinset_eq_empty_iff t).mp h))
  have htK := K.isRelLowerSet_faces.mem_of_le hsK (show t.toFinset ⊆ s.toFinset from
    fun x hx => List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hx))) htn
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp ((hw _).mpr htK)).2)
  have hu' : u.map e ∈ labeled e ws := List.mem_map_of_mem hu
  have es : sortedFace vs (s.map e) = s.map e := (ho _ hh).2.2
  have et : (t.map e).Sublist vs := (ht.map e).trans (es ▸ List.filter_sublist)
  have equ : (u.map e).toFinset = (t.map e).toFinset := by
    have maps (l : List V) : (l.map e).toFinset = l.toFinset.image e := by ext x;simp
    rw [maps,maps,eu]
  have ew := (ho _ hu').2.2.symm.trans ((sorted_agree vs _ _ equ).trans (sorted_sublist et hn))
  exact ew ▸ hu'

theorem normalized_presentation {K : AbstractSimplicialComplex V} {e : V → Label} (he : Function.Injective e)
    {fs : Raw} (hl : Lists K e fs) : Presentation (normalize fs) :=
  presentation_of_lists (hl.normalize he) (simple_norm fs)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
