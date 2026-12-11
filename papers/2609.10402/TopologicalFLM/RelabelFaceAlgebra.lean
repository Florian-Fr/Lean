module

public import TopologicalFLM.FaceAlgebraKit

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {F U V : Type} [Field F] [DecidableEq F] [DecidableEq U] [DecidableEq V]
variable (e : U → V) (he : Function.Injective e)
omit [DecidableEq U] [DecidableEq V] in
theorem level_map (s : List (List U)) (d : ℕ) : level (labeled e s) d = labeled e (level s d) := by
  simp [level,labeled,List.filter_map,Function.comp_def]
omit [DecidableEq U] [DecidableEq V] in
theorem lower_map (s : List (List U)) (d : ℕ) : lower (labeled e s) d = labeled e (lower s d) := by
  cases d with | zero => rfl | succ d => exact level_map e s d
omit [DecidableEq U] [DecidableEq V] [DecidableEq F] in
theorem delta_map (f : List V → F) (w : List U) : delta f (w.map e) = delta (fun t => f (t.map e)) w := by
  unfold delta
  apply Fintype.sum_equiv (finCongr (List.length_map (f := e)))
  intro i
  exact congrArg (fun t => (-1:F)^i.val * f t) (List.eraseIdx_map e w i.val)
include he in
omit [DecidableEq F] in
theorem ind_map (u w : List U) : ind (F := F) (u.map e) (w.map e) = ind u w := by
  simp only [ind,(List.map_injective_iff.mpr he).eq_iff]
include he in
omit [DecidableEq F] in
theorem rows_map (s t : List (List U)) : rows (F := F) (labeled e s) (labeled e t) = rows s t := by
  simp [rows,labeled,Function.comp_def,delta_map,ind_map e he]
include he in
omit [DecidableEq F] in
theorem incoming_map (s t : List (List U)) : incoming (F := F) (labeled e s) (labeled e t) = incoming s t := by
  simp [incoming,labeled,Function.comp_def,delta_map,ind_map e he]
include he in
theorem basisFaces_map (s : List (List U)) (d : ℕ) : basisFaces (F := F) (labeled e s) d = basisFaces s d := by
  simp only [basisFaces,level_map,lower_map,incoming_map e he,rows_map e he]
  rw [labeled,List.length_map]
include he in
omit [DecidableEq F] in
theorem value_map (s : List (List U)) (v : List F) (w : List U) : value (labeled e s) v (w.map e) = value s v w := by
  simp [value,labeled,Function.comp_def,ind_map e he]
include he in
omit [DecidableEq F] in
theorem cupVector_map (s : List (List U)) (a b : ℕ) (v w : List F) : cupVector (labeled e s) a b v w = cupVector s a b v w := by
  simp only [cupVector,level_map]
  change ((level s (a+b)).map (List.map e)).map _ = _
  rw [List.map_map];apply List.map_congr_left;intro u _
  simp only [Function.comp_apply,cup,← List.map_take,← List.map_drop,value_map e he]
include he in
theorem ops_map (s : List (List U)) : faceOps F (labeled e s) = faceOps F s := by
  simp only [faceOps,unitCoords,productCoords,representative,rank,faceWidth,level_map,lower_map,
    basisFaces_map e he,incoming_map e he,cupVector_map e he]
  simp only [labeled,List.length_map,List.map_map,Function.comp_def]

omit [DecidableEq U] [DecidableEq V] in
theorem presentation_unlabel {e : U → V} (he : Function.Injective e) (s : List (List U)) (h : Presentation (labeled e s)) :
    Presentation s := by
  refine ⟨List.Nodup.of_map _ h.unique,?_⟩
  intro w hw v hv hn
  have hm := h.closed (w.map e) (List.mem_map_of_mem hw) (v.map e) (hv.map e) (by simpa using hn)
  obtain ⟨u,hu,heu⟩ := List.mem_map.mp hm
  exact (List.map_injective_iff.mpr he heu) ▸ hu

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
