module

public import TopologicalFLM.FaceWordSystems

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FaceWords
open TopComb

variable {A B : Type} [DecidableEq A] [DecidableEq B] (e : A → B) (he : Function.Injective e)

include he in
theorem index_map (a : A) (l : List A) : (l.map e).idxOf (e a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases h : b = a <;> simp [h,he.eq_iff,ih]

include he in
theorem same_map (u v : List A) : same (u.map e) (v.map e) = same u v := by
  simp [same,included,List.all_map,Function.comp_def,he.eq_iff]

variable {s : A → A} {r : B → B} (comm : ∀ a,r (e a) = e (s a))
include he comm in
theorem value_map (vs w : List A) : value r (vs.map e) (w.map e) = value s vs w := by
  have b : bucket r (vs.map e) (w.map e) = (bucket s vs w).map e := by
    simp [bucket,number,List.map_flatMap,List.filter_map,Function.comp_def,comm,index_map e he];rfl
  simp [value,b,List.map_map,Function.comp_def,index_map e he,comm]

include he comm in
theorem orbitWord_map (ls : Facets A) (u : List A) :
    orbitWord r (labeled e ls) (u.map e) = orbitWord s ls u := by
  have h : (u.map e).map r = (u.map s).map e := by simp [List.map_map,Function.comp_def,comm]
  unfold orbitWord labeled
  rw [List.map_map,h]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,same_map e he]

include he comm in
theorem row_map (ls : Facets A) (vs w : List A) :
    row r (vs.map e) (labeled e ls) (w.map e) = row s vs ls w := by
  have remv (a : A) : removed (w.map e) (e a) = (removed w a).map e := by
    simp [removed,List.filter_map,Function.comp_def,he.eq_iff]
  simp [row,List.map_map,Function.comp_def,remv,orbitWord_map e he comm,value_map e he comm]

include he comm in
theorem fullHeight_map (ls : Facets A) : fullHeight r (labeled e ls) = fullHeight s ls := by
  have f : (labeled e ls).flatten = ls.flatten.map e := by rw [labeled,←List.map_flatten]
  have eqn (d : ℕ) : rows r (ls.flatten.map e) (labeled e ls) d = rows s ls.flatten ls d := by
    have cut : (labeled e ls).filter (fun w => decide (w.length = d+1)) =
        (ls.filter (fun w => decide (w.length = d+1))).map (List.map e) := by
      simp [labeled,List.filter_map,Function.comp_def]
    unfold rows
    rw [cut,List.map_map]
    apply List.map_congr_left
    intro a _;exact row_map e he comm ls ls.flatten a
  simp only [fullHeight,f,List.length_map,eqn]

end TopologicalFLM.Algorithms.TapeMachine.FaceWords
