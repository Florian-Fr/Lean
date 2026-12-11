module

public import TopologicalFLM.FaceZeroValues
public import TauCeti.AlgebraicTopology.SimplicialComplex.IsCone

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open FieldMatrix
variable {V F : Type} [DecidableEq V] [Field F]
variable {fs : Facets V} {v : V}

/-- Evaluate on the uniquely ordered simplex obtained by adjoining the apex, with the sign
of its position. The primitive vanishes on faces already containing the apex. -/
def conePrimitive (fs : Facets V) (v : V) (f : List V → F) (w : List V) : F :=
  if v ∈ w then 0 else
    if H : ∃ u ∈ fs, u.toFinset = insert v w.toFinset then
      (-1 : F) ^ (H.choose.idxOf v) * f H.choose
    else 0

private theorem insert_erase_vertices {w : List V} (hv : v ∈ w) :
    insert v (w.erase v).toFinset = w.toFinset := by
  ext a
  by_cases ha : a = v
  · simpa [ha] using hv
  simp [ha,List.mem_erase_of_ne ha]

private theorem primitive_erase (hu : (fs.map List.toFinset).Nodup)
    {u : List V} (hw : u ∈ fs) (hn : u.Nodup) (hv : v ∈ u) (f : List V → F) :
    conePrimitive fs v f (u.erase v) = (-1 : F) ^ u.idxOf v * f u := by
  have he := insert_erase_vertices hv
  have ex : ∃ t ∈ fs, t.toFinset = insert v (u.erase v).toFinset := ⟨u,hw,he.symm⟩
  have chosen := List.inj_on_of_nodup_map hu ex.choose_spec.1 hw (ex.choose_spec.2.trans he)
  simp only [conePrimitive,ite_eq_right (fun h => (hn.mem_erase_iff.mp h).1 rfl),dite_eq_left ex,chosen]

/-- If every other deletion contributes zero, the coboundary is the signed apex deletion. -/
private theorem delta_apex (f : List V → F) {u : List V} (hn : u.Nodup) (hv : v ∈ u)
    (away : ∀ i : Fin u.length, v ∈ u.eraseIdx i.val → f (u.eraseIdx i.val) = 0) :
    delta f u = (-1 : F) ^ u.idxOf v * f (u.erase v) := by
  let k : Fin u.length := ⟨u.idxOf v,List.idxOf_lt_length_iff.mpr hv⟩
  have ek : u.get k = v := List.getElem_idxOf _
  rw [delta,Finset.sum_eq_single k]
  · rw [← hn.erase_get k,ek]
  · intro i _ hi
    have ne : v ≠ u.get i := fun eq => hi (hn.get_inj_iff.mp (eq.symm.trans ek.symm))
    have hm : v ∈ u.eraseIdx i.val := (hn.erase_get i) ▸ ((List.mem_erase_of_ne ne).mpr hv)
    rw [away i hm,mul_zero]
  · simp

private theorem delta_primitive_apex (hu : (fs.map List.toFinset).Nodup)
    {u : List V} (hw : u ∈ fs) (hn : u.Nodup) (hv : v ∈ u) (f : List V → F) :
    delta (conePrimitive fs v f) u = f u := by
  rw [delta_apex _ hn hv (fun i hi => by simp [conePrimitive,hi]),primitive_erase hu hw hn hv,
    ← mul_assoc,← mul_pow]
  simp

variable {K : AbstractSimplicialComplex V}
variable (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)
variable (full : ∀ a, a ∈ faces fs ↔ a ∈ K)
variable (unique : (fs.map List.toFinset).Nodup) (simple : ∀ w ∈ fs, w.Nodup)
variable (cone : PreAbstractSimplicialComplex.IsCone K.toPreAbstractSimplicialComplex v)

include h carried full unique simple cone

/-- Every positive-degree cocycle on a cone is the coboundary of the explicit apex primitive. -/
theorem cone_coboundary (d : ℕ) (f : List V → F) (closed : Closed fs (d+1) f)
    {w : List V} (hw : w ∈ level fs (d+1)) : delta (conePrimitive fs v f) w = f w := by
  have ⟨hm,hl⟩ := mem_level.mp hw
  by_cases hv : v ∈ w
  · exact delta_primitive_apex unique hm (simple w hm) hv f
  let g := fun t => delta (conePrimitive fs v f) t - f t
  have gz {t : List V} (ht : t ∈ fs) (vt : v ∈ t) : g t = 0 :=
    sub_eq_zero.mpr (delta_primitive_apex unique ht (simple t ht) vt f)
  have supface : insert v w.toFinset ∈ K := cone.insert_mem (carried w hm)
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp ((full _).mpr supface)).2)
  have vu : v ∈ u := List.mem_toFinset.mp (eu ▸ Finset.mem_insert_self ..)
  have nu := simple u hu
  have setEq : (u.erase v).toFinset = w.toFinset := by
    ext a
    simp only [List.mem_toFinset,nu.mem_erase_iff]
    have H (k : V) : k ∈ u ↔ k = v ∨ k ∈ w := by
      rw [←List.mem_toFinset,eu,Finset.mem_insert,List.mem_toFinset]
    rw [H]
    grind
  have nonempty : u.erase v ≠ [] := by
    intro eq
    rw [eq] at setEq
    have : w = [] := (List.toFinset_eq_empty_iff w).mp setEq.symm
    simp [this] at hl
  have erased := List.inj_on_of_nodup_map unique (h.closed _ hu _ List.erase_sublist nonempty) hm setEq
  have len := List.length_erase_of_mem vu
  rw [erased,hl] at len
  have hlevel : u ∈ level fs ((d+1)+1) := mem_level.mpr ⟨hu,by omega⟩
  have dg : delta g u = 0 := by
    dsimp only [g]
    rw [delta_sub,delta_squared,closed u hlevel,sub_self]
  rw [delta_apex g nu vu (fun i hi => gz (mem_level.mp (deleted_face h hlevel i)).1 hi),erased] at dg
  exact sub_eq_zero.mp ((mul_eq_zero.mp dg).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- The computed cycles and boundaries coincide in every positive degree of a cone. -/
theorem cone_cycles_eq_boundaries (d : ℕ) : Z F fs (d+1) = B F fs (d+1) := by
  apply le_antisymm _ (boundaries_cycles h _)
  intro x hx
  let f := eval (level fs (d+1)) x
  have closed : Closed fs (d+1) f := (cycles_iff ..).mp hx
  have eq : wordVec fs (d+1) (delta (conePrimitive fs v f)) = x := by
    funext j
    rw [wordVec,read_map,cone_coboundary h carried full unique simple cone d f closed (List.get_mem _ j)]
    exact eval_get _ (level_nodup h _) x j
  exact eq ▸ exact_differential h d (conePrimitive fs v f)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
