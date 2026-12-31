import RandomThresholds.LocalGlobalLoopCircle
import RandomThresholds.TopologyRealization

/-! Actual barycentric traversal words of the triangular-cell model,
with twice the dart length, exact concatenation and reversal. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section
variable {V E F : Type*} (X : TriComplex V E F)

def baryWord (w : List (Dart E)) : List (Cell V E F) :=
  w.flatMap (fun d => [Cell.vertex (X.start d),Cell.edge d.1])

@[simp] theorem baryWord_append (u v : List (Dart E)) : baryWord X (u++v)=baryWord X u++baryWord X v := by
  simp [baryWord]

@[simp] theorem baryWord_length (w : List (Dart E)) : (baryWord X w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [baryWord,List.length_flatMap]; omega

theorem fullEdgeWord_eq_vertexWord {ι : Type*} {K : AbstractSimplicialComplex ι} {a b : ι} (p : K.EdgePath a b) :
    fullEdgeWord p=p.vertexWord := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [EdgePath.vertexWord,ih]

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem baryWord_eq_edgeWord {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    edgeWord (X.baryPath hw)=baryWord X w := by
  have h := BaryImage.vertexWord X (X.baryPath_image hw)
  rw [← fullEdgeWord_eq_vertexWord] at h
  exact List.append_cancel_right h

theorem baryPath_length {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    edgePathLength (X.baryPath hw)=2*w.length := by
  rw [← edgeWord_length,baryWord_eq_edgeWord,baryWord_length]

theorem baryWord_null {a : V} {w : List (Dart E)} (h : X.PathRel a a w []) :
    EdgePathGroup.mk (X.baryPath h.valid.1)=1 := by
  have h' := X.baryClass_pathRel h
  rw [X.baryClass_nil] at h'
  exact h'

theorem baryWord_head {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) (hn : 0<w.length) :
    ∃ l, baryWord X w=Cell.vertex a::l := by
  rw [← baryWord_eq_edgeWord X hw]
  apply edgeWord_head
  rw [edgeWord_length,baryPath_length]
  omega

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem baryWord_reverse_full {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    baryWord X (reverseWord w)++[Cell.vertex a]=(baryWord X w++[Cell.vertex b]).reverse := by
  induction hw with
  | nil => rfl
  | @cons d b w hw ih =>
    have hr : reverseWord (d::w)=reverseWord w++[d.rev] := by simp [reverseWord]
    rw [hr,baryWord_append]
    change (baryWord X (reverseWord w)++[Cell.vertex (X.start d.rev),Cell.edge d.rev.1])++[Cell.vertex (X.start d)] =
      ((Cell.vertex (X.start d)::Cell.edge d.1::baryWord X w)++[Cell.vertex b]).reverse
    have hf : X.start d.rev=X.finish d := rfl
    rw [hf]
    change (baryWord X (reverseWord w)++[Cell.vertex (X.finish d),Cell.edge d.1])++[Cell.vertex (X.start d)] = _
    simp only [List.cons_append,List.reverse_cons,List.append_assoc]
    rw [← ih]
    simp

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem baryWord_reverse {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (l : List (Cell V E F)) (h : baryWord X w=Cell.vertex a::l) :
    baryWord X (reverseWord w)=Cell.vertex b::l.reverse := by
  have h' := baryWord_reverse_full X hw
  rw [h] at h'
  have H : baryWord X (reverseWord w)++[Cell.vertex a]=(Cell.vertex b::l.reverse)++[Cell.vertex a] := by
    simpa only [List.cons_append,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append] using h'
  exact List.append_cancel_right H

theorem bary_shortDrawing (r : ℕ) {a : V} {w : List (Dart E)} (h : X.PathRel a a w [])
    (hl : 3≤2*w.length) (hr : 2*w.length≤r) :
    WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) r)) ((baryWord X w).map Sum.inl) (6*w.length) := by
  have H := shortNull_wordDrawing r (X.baryPath h.valid.1) (baryWord_null X h)
    (by rwa [baryPath_length]) (by rwa [baryPath_length])
  rwa [baryWord_eq_edgeWord,baryPath_length,← Nat.mul_assoc] at H

end
end RandomThresholds.LocalGlobal
