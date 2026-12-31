import RandomThresholds.PruningShortening

/-! Exact walk/dart bridges for short replacements. The original typed
word is split at genuine lifted vertices, the new word is strictly
shorter, and the actual projected two-path loop is null in the base
state with its exact word labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph
variable {V E F : Type*} (X : TriComplex V E F)

/-- Retain the actual ordered traversal of a typed dart word in the
simple graph; no arbitrary path selection or shortening occurs here. -/
def graphWalkOfWord : (w : List (Dart E)) → {a b : V} → X.Walk a b w → X.dartGraph.Walk a b
  | [], a, _b, hw => (SimpleGraph.Walk.nil : X.dartGraph.Walk a a).copy rfl (Walk.nil_eq X hw)
  | d::w, _a, _b, hw => (SimpleGraph.Walk.cons (X.dart_adj d)
      (graphWalkOfWord w (Walk.cons_data X hw).2)).copy (Walk.cons_data X hw).1 rfl

theorem graphWalkOfWord_length {a b : V} (w : List (Dart E)) (hw : X.Walk a b w) :
    (X.graphWalkOfWord w hw).length = w.length := by
  induction w generalizing a with
  | nil => simp [graphWalkOfWord]
  | cons d w ih => simp [graphWalkOfWord,ih]

theorem graphWalkOfWord_split {a b : V} (w : List (Dart E)) (hw : X.Walk a b w) (i : ℕ) :
    X.Walk a ((X.graphWalkOfWord w hw).getVert i) (w.take i) ∧
      X.Walk ((X.graphWalkOfWord w hw).getVert i) b (w.drop i) := by
  induction w generalizing a i with
  | nil =>
    have h := Walk.nil_eq X hw
    subst b
    simpa [graphWalkOfWord] using (show X.Walk a a [] ∧ X.Walk a a [] from ⟨.nil _,.nil _⟩)
  | cons d w ih =>
    obtain ⟨h,hr⟩ := Walk.cons_data X hw
    subst a
    cases i with
    | zero => simpa only [SimpleGraph.Walk.getVert_zero,List.take_zero,List.drop_zero] using (show X.Walk (X.start d) (X.start d) [] ∧ X.Walk (X.start d) b (d::w) from ⟨.nil _,hw⟩)
    | succ i =>
      obtain ⟨h₁,h₂⟩ := ih hr i
      simpa only [graphWalkOfWord,SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.getVert_cons_succ,List.take_succ_cons,List.drop_succ_cons] using (show X.Walk (X.start d) _ (d::w.take i) ∧ X.Walk _ b (w.drop i) from ⟨.cons d h₁,h₂⟩)

theorem graphWalkOfWord_segment {a b : V} (w : List (Dart E)) (hw : X.Walk a b w) (i n : ℕ) :
    X.Walk ((X.graphWalkOfWord w hw).getVert i) ((X.graphWalkOfWord w hw).getVert (i+n))
      ((w.drop i).take n) := by
  induction w generalizing a i with
  | nil =>
    have h := Walk.nil_eq X hw
    subst b
    simpa [graphWalkOfWord] using (Walk.nil (X := X) a)
  | cons d w ih =>
    obtain ⟨h,hr⟩ := Walk.cons_data X hw
    subst a
    cases i with
    | zero =>
      simpa only [Nat.zero_add,SimpleGraph.Walk.getVert_zero,List.drop_zero] using
        (X.graphWalkOfWord_split (d::w) hw n).1
    | succ i =>
      simpa only [graphWalkOfWord,SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.getVert_cons_succ,List.drop_succ_cons,Nat.succ_add] using ih hr i

/-- Every actual graph walk is realized by an ordered typed dart word of
the identical length, even in the presence of parallel edge identities. -/
theorem graphWalk_toWord {a b : V} (p : X.dartGraph.Walk a b) :
    ∃ w : List (Dart E), X.Walk a b w ∧ w.length = p.length := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons h p ih =>
    obtain ⟨d,hd,hf⟩ := h
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨d::w,?_,by change w.length+1 = p.length+1; omega⟩
    rw [← hf] at hw
    exact hd ▸ Walk.cons d hw

#print axioms graphWalkOfWord_split
#print axioms graphWalkOfWord_segment
#print axioms graphWalk_toWord
end RandomThresholds.TriComplex

namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable (X : TriComplex V E F) {S : FaceState X.incident} {m : ℕ}
variable (Q : ThinVoltageCertificate X S m)

abbrev LiftedDart := Dart (Q.G × StateEdge X S)

def projectedWord (w : List (LiftedDart X Q)) : List (Dart (StateEdge X S)) :=
  w.map projectCoverDart

/-- A single actual shortening certificate, preserving all original
dart labels outside the replaced portion. -/
structure DartShortcut (b : Q.G × V) (w : List (LiftedDart X Q)) where
  a : Q.G × V
  c : Q.G × V
  before : List (LiftedDart X Q)
  middle : List (LiftedDart X Q)
  after : List (LiftedDart X Q)
  replacement : List (LiftedDart X Q)
  original_eq : w = before ++ middle ++ after
  before_walk : (Q.voltage.cover X).Walk b a before
  middle_walk : (Q.voltage.cover X).Walk a c middle
  after_walk : (Q.voltage.cover X).Walk c b after
  replacement_walk : (Q.voltage.cover X).Walk a c replacement
  middle_length : middle.length = 2*(6*m+1)
  replacement_short : replacement.length < middle.length
  projected_null : (stateComplex X S).PathRel a.2 a.2
    (projectedWord X Q (middle ++ reverseWord replacement)) []

theorem ThinVoltageCertificate.dartShortcut {b : Q.G × V}
    (w : List (LiftedDart X Q)) (hw : (Q.voltage.cover X).Walk b b w)
    (hlen : 2*(6*m+1) ≤ w.length) : Nonempty (DartShortcut X Q b w) := by
  let Y := Q.voltage.cover X
  let p := Y.graphWalkOfWord w hw
  have hp := Y.graphWalkOfWord_length w hw
  change p.length = w.length at hp
  obtain ⟨i,hi,q,hq⟩ := Q.shortening X p (hp.symm ▸ hlen)
  let n := 2*(6*m+1)
  let a := p.getVert i
  let c := p.getVert (i+n)
  let u := w.take i
  let v := (w.drop i).take n
  let t := w.drop (i+n)
  obtain ⟨z,hz,hzl⟩ := Y.graphWalk_toWord q
  have hu : Y.Walk b a u := (Y.graphWalkOfWord_split w hw i).1
  have hv : Y.Walk a c v := Y.graphWalkOfWord_segment w hw i n
  have ht : Y.Walk c b t := (Y.graphWalkOfWord_split w hw (i+n)).2
  have heq : w = u++v++t := by
    simp only [u,v,t,List.append_assoc,← List.drop_drop,List.take_append_drop]
  have hvl : v.length = n := by
    dsimp [v]
    rw [List.length_take,List.length_drop,Nat.min_eq_left]
    omega
  have hn : (stateComplex X S).PathRel a.2 a.2
      (projectedWord X Q (v++reverseWord z)) [] := by
    have H := Q.null X (hv.append hz.reverse)
    exact (stateComplex X S).project_cover_pathRel Q.voltage.val Q.voltage.faces H
  exact ⟨⟨a,c,u,v,t,z,heq,hu,hv,ht,hz,hvl,by omega,hn⟩⟩

namespace DartShortcut
variable {X Q} {b : Q.G × V} {w : List (LiftedDart X Q)} (D : DartShortcut X Q b w)

def shortenedWord : List (LiftedDart X Q) := D.before ++ D.replacement ++ D.after

theorem shortened_walk : (Q.voltage.cover X).Walk b b D.shortenedWord :=
  (D.before_walk.append D.replacement_walk).append D.after_walk

theorem shortened_length : D.shortenedWord.length < w.length := by
  have hlen := congrArg List.length D.original_eq
  simp only [List.length_append] at hlen
  simp only [shortenedWord,List.length_append]
  have h := D.replacement_short
  omega

theorem projected_loop_length :
    (projectedWord X Q (D.middle ++ reverseWord D.replacement)).length < 4*(6*m+1) := by
  simp only [projectedWord,List.length_map,List.length_append,reverseWord,List.length_reverse]
  have h₁ := D.middle_length
  have h₂ := D.replacement_short
  omega

end DartShortcut

#print axioms ThinVoltageCertificate.dartShortcut
#print axioms DartShortcut.shortened_length
#print axioms DartShortcut.projected_loop_length
end RandomThresholds.Pruning
