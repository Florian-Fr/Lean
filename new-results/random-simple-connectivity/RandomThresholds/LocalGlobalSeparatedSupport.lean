import RandomThresholds.LocalGlobalMinimalSupport
import RandomThresholds.TopologyVertexMorphism

/-! Deleting any edge/face piece attached to the retained complex only at
vertices preserves nullity of all retained loops. A constant-vertex
word morphism sends retained darts to conjugates in the root component,
and everything else to the identity. This avoids any assumption about
connectedness of either piece or a presentation-level free-product axiom. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (S : FaceState X.incident) (a : V)

def stateReach (v : V) : Prop := Nonempty ((stateComplex X S).WordClass a v)

noncomputable def statePotential (v : V) (h : stateReach X S a v) :
    (stateComplex X S).WordClass a v := Classical.choice h

theorem stateReach_finish (d : Dart (StateEdge X S)) (h : stateReach X S a ((stateComplex X S).start d)) :
    stateReach X S a ((stateComplex X S).finish d) :=
  ⟨(statePotential X S a _ h).comp (WordClass.ofDart d)⟩

theorem stateReach_start (d : Dart (StateEdge X S)) (h : stateReach X S a ((stateComplex X S).finish d)) :
    stateReach X S a ((stateComplex X S).start d) :=
  ⟨(statePotential X S a _ h).comp (WordClass.ofDart (X:=(stateComplex X S)) d).inv⟩

noncomputable def stateConjugate {v t : V} (h : stateReach X S a v)
    (k : stateReach X S a t) (p : (stateComplex X S).WordClass v t) : (stateComplex X S).WordClass a a :=
  ((statePotential X S a v h).comp p).comp (statePotential X S a t k).inv

theorem stateConjugate_id {v : V} (h : stateReach X S a v) :
    stateConjugate X S a h h (WordClass.id v) = WordClass.id a := by
  simp [stateConjugate]

theorem stateConjugate_comp {v t z : V} (h : stateReach X S a v)
    (k : stateReach X S a t) (l : stateReach X S a z) (p : (stateComplex X S).WordClass v t)
    (q : (stateComplex X S).WordClass t z) :
    (stateConjugate X S a h k p).comp (stateConjugate X S a k l q) =
      stateConjugate X S a h l (p.comp q) := by
  simp only [stateConjugate,WordClass.comp_assoc]
  rw [← WordClass.comp_assoc (statePotential X S a t k).inv,
    WordClass.inv_comp,WordClass.id_comp]

noncomputable def separatedDart (d : Dart E) : (stateComplex X S).WordClass a a := by
  classical
  by_cases he : d.1 ∈ S.edges
  · let e : Dart (StateEdge X S) := (⟨d.1,he⟩,d.2)
    by_cases ha : stateReach X S a (X.start d)
    · exact stateConjugate X S a ha (stateReach_finish X S a e ha) (WordClass.ofDart (X:=(stateComplex X S)) e)
    · exact WordClass.id a
  · exact WordClass.id a

theorem separatedDart_kept (d : Dart (StateEdge X S))
    (h : stateReach X S a ((stateComplex X S).start d)) :
    separatedDart X S a ((stateCellMap X S).dart d) =
      stateConjugate X S a h (stateReach_finish X S a d h) (WordClass.ofDart d) := by
  classical
  rcases d with ⟨⟨d,hd⟩,b⟩
  change stateReach X S a (X.start (d,b)) at h
  simp [separatedDart,stateCellMap,CellMap.dart,hd,h]
  rfl

theorem separatedDart_unreachable (d : Dart (StateEdge X S))
    (h : ¬ stateReach X S a ((stateComplex X S).start d)) :
    separatedDart X S a ((stateCellMap X S).dart d) = WordClass.id a := by
  classical
  rcases d with ⟨⟨d,hd⟩,b⟩
  change ¬ stateReach X S a (X.start (d,b)) at h
  simp [separatedDart,stateCellMap,CellMap.dart,hd,h]

theorem separatedDart_removed (d : Dart E) (h : d.1 ∉ S.edges) :
    separatedDart X S a d = WordClass.id a := by
  classical
  simp [separatedDart,h]

theorem stateReach_of_walk {v t : V} {w : List (Dart (StateEdge X S))}
    (h : (stateComplex X S).Walk v t w) (hv : stateReach X S a v) : stateReach X S a t :=
  ⟨(statePotential X S a _ hv).comp (WordClass.mk h)⟩

theorem separated_eval_kept {v t : V} {w : List (Dart (StateEdge X S))}
    (hw : (stateComplex X S).Walk v t w) (hv : stateReach X S a v) :
    X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
      (w.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hw) =
    stateConjugate X S a hv (stateReach_of_walk X S a hw hv) (WordClass.mk hw) := by
  induction hw with
  | nil => exact (stateConjugate_id X S a hv).symm
  | @cons d t w hw ih =>
    have hfinish := stateReach_finish X S a d hv
    change (separatedDart X S a ((stateCellMap X S).dart d)).comp
        (X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
          (w.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hw)) = _
    rw [separatedDart_kept X S a d hv,ih hfinish,stateConjugate_comp]
    rfl

theorem separated_eval_unreachable {v t : V} {w : List (Dart (StateEdge X S))}
    (hw : (stateComplex X S).Walk v t w) (hv : ¬ stateReach X S a v) :
    X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
      (w.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hw) = WordClass.id a := by
  induction hw with
  | nil => rfl
  | @cons d t w hw ih =>
    have hfinish : ¬ stateReach X S a ((stateComplex X S).finish d) := fun h =>
      hv (stateReach_start X S a d h)
    change (separatedDart X S a ((stateCellMap X S).dart d)).comp
        (X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
          (w.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hw)) = _
    rw [separatedDart_unreachable X S a d hv,ih hfinish,WordClass.id_comp]

theorem separated_eval_removed {v t : V} {w : List (Dart E)}
    (hw : X.Walk v t w) (h : ∀ d ∈ w, d.1 ∉ S.edges) :
    X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a) w hw = WordClass.id a := by
  induction hw with
  | nil => rfl
  | cons d hw ih =>
    rw [X.evalMappedWord_cons _ _ _ d hw, separatedDart_removed X S a d (h d (by simp)),
      ih (fun e he => h e (by simp [he])),WordClass.id_comp]

/-- If an actual retained loop is null in the retained complex, its
conjugated evaluation is the identity, whether rooted in the selected
connected component or not. -/
theorem separated_eval_null {v : V} {w : List (Dart (StateEdge X S))}
    (hw : (stateComplex X S).PathRel v v w []) :
    X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
      (w.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hw.valid.1) = WordClass.id a := by
  classical
  by_cases hv : stateReach X S a v
  · rw [separated_eval_kept X S a hw.valid.1 hv,WordClass.sound hw]
    exact stateConjugate_id X S a hv
  · exact separated_eval_unreachable X S a hw.valid.1 hv

/-- A genuine word morphism as soon as each discarded face has only
discarded edges. Retained faces have actual retained relators. -/
noncomputable def separatedMorphism
    (sep : ∀ f ∉ S.faces, ∀ i, (X.boundary f i).1 ∉ S.edges) :
    X.VertexWordMorphism (stateComplex X S) (fun _ => a) where
  dart := separatedDart X S a
  spur d := by
    classical
    by_cases he : d.1 ∈ S.edges
    · let e : Dart (StateEdge X S) := (⟨d.1,he⟩,d.2)
      exact separated_eval_null X S a (PathRel.spur (X:=(stateComplex X S)) e)
    · exact separated_eval_removed X S a (Walk.spur d) (by
        intro e hew
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hew
        rcases hew with rfl | rfl <;> exact he)
  triangle f := by
    classical
    by_cases hf : f ∈ S.faces
    · exact separated_eval_null X S a (PathRel.triangle (X:=(stateComplex X S)) ⟨f,hf⟩)
    · apply separated_eval_removed
      intro d hd
      simp only [faceWord,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl | rfl
      all_goals exact sep f hf _

theorem state_lift_walk {v t : V} {w : List (Dart E)} (hw : X.Walk v t w)
    (h : ∀ d ∈ w, d.1 ∈ S.edges) :
    ∃ q, (stateComplex X S).Walk v t q ∧ q.map (stateCellMap X S).dart = w := by
  induction hw with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons d hw ih =>
    obtain ⟨q,hq,hmap⟩ := ih (fun e he => h e (by simp [he]))
    let e : Dart (StateEdge X S) := (⟨d.1,h d (by simp)⟩,d.2)
    refine ⟨e::q,.cons e hq,?_⟩
    rw [List.map_cons,hmap]
    rfl

theorem separated_null_support (sep : ∀ f ∉ S.faces, ∀ i, (X.boundary f i).1 ∉ S.edges)
    {w : List (Dart E)} (hw : X.PathRel a a w [])
    (h : ∀ d ∈ w, d.1 ∈ S.edges) :
    NullSupportingState X a w S := by
  obtain ⟨q,hq,hmap⟩ := state_lift_walk X S hw.valid.1 h
  refine ⟨q,?_,hmap⟩
  let g := separatedMorphism X S a sep
  have hn := congrArg g.mapClass (WordClass.sound hw)
  change g.mapClass (WordClass.mk hw.valid.1) = WordClass.id a at hn
  have hh : X.evalMappedWord (stateComplex X S) (fun _ => a) (separatedDart X S a)
      (q.map (stateCellMap X S).dart) ((stateCellMap X S).mapWalk hq) = WordClass.id a := by
    subst w
    exact hn
  have ha : stateReach X S a a := ⟨WordClass.id _⟩
  rw [separated_eval_kept X S a hq ha] at hh
  change ((statePotential X S a a ha).comp (WordClass.mk hq)).comp
    (statePotential X S a a ha).inv = _ at hh
  have H := congrArg (fun u : (stateComplex X S).WordClass a a =>
    ((statePotential X S a a ha).inv.comp u).comp (statePotential X S a a ha)) hh
  simp only [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id] at H
  rw [← WordClass.comp_assoc (statePotential X S a a ha).inv, WordClass.inv_comp,
    WordClass.id_comp] at H
  exact WordClass.eq_of_mk hq (.nil _) H

#print axioms separatedMorphism
#print axioms separated_null_support
end RandomThresholds.Pruning
