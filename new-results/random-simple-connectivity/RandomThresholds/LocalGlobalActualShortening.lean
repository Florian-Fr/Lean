import RandomThresholds.LocalGlobalBaryRestore
import RandomThresholds.PruningShorteningChain
import RandomThresholds.TopologyNormalizationEquiv

/-! The actual finite universal-cover shortening chain yields genuine
weak diagrams in a single ambient multicap target, with a linear
bound in the original length. Local-state darts are sent to their
actual ambient edge labels, not unidentified endpoint pairs. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable (X : TriComplex V E F) {S : FaceState X.incident} {m : ℕ} (Q : ThinVoltageCertificate X S m)

def ambientWord (w : List (LiftedDart X Q)) : List (Dart E) :=
  (projectedWord X Q w).map (stateCellMap X S).dart

@[simp] theorem ambientWord_length (w : List (LiftedDart X Q)) : (ambientWord X Q w).length=w.length := by
  simp [ambientWord,projectedWord]

@[simp] theorem ambientWord_append (u v : List (LiftedDart X Q)) :
    ambientWord X Q (u++v)=ambientWord X Q u++ambientWord X Q v := by
  simp [ambientWord,projectedWord]

@[simp] theorem ambientWord_reverse (w : List (LiftedDart X Q)) :
    ambientWord X Q (reverseWord w)=reverseWord (ambientWord X Q w) := by
  simp only [ambientWord,projectedWord,reverseWord,List.map_reverse,List.map_map]
  rfl

theorem ambientWalk {a b : Q.G × V} {w : List (LiftedDart X Q)}
    (hw : (Q.voltage.cover X).Walk a b w) : X.Walk a.2 b.2 (ambientWord X Q w) :=
  (stateCellMap X S).mapWalk ((stateComplex X S).project_cover_walk Q.voltage.val Q.voltage.faces hw)

theorem ambientNull {b : Q.G × V} {w : List (LiftedDart X Q)}
    (hw : (Q.voltage.cover X).Walk b b w) : X.PathRel b.2 b.2 (ambientWord X Q w) [] :=
  (stateCellMap X S).mapPathRel ((stateComplex X S).project_cover_pathRel Q.voltage.val Q.voltage.faces (Q.null X hw))

theorem ambientShortcutNull {b : Q.G × V} {w : List (LiftedDart X Q)} (D : DartShortcut X Q b w) :
    X.PathRel D.a.2 D.a.2 (ambientWord X Q D.replacement++reverseWord (ambientWord X Q D.middle)) [] := by
  have H := (stateCellMap X S).mapPathRel D.projected_null
  change X.PathRel D.a.2 D.a.2 (ambientWord X Q (D.middle++reverseWord D.replacement)) [] at H
  rw [ambientWord_append,ambientWord_reverse] at H
  simpa using PathRel.reverse X H

def capRadius (m : ℕ) : ℕ := 8*(6*m+1)+4
def capStepCost (m : ℕ) : ℕ := 5*capRadius m+8

theorem shorteningChain_drawing {b : Q.G × V} {w : List (LiftedDart X Q)} {k : ℕ}
    (H : ShorteningChain X Q b w k) :
    2≤w.length → WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) (capRadius m)))
      (capBaryWord X (capRadius m) (ambientWord X Q w)) (capStepCost m*(k+1)) := by
  induction H with
  | short w hw hs =>
    intro hl
    have hd := capBary_shortDrawing X (capRadius m) (ambientNull X Q hw)
      (by rw [ambientWord_length]; omega) (by rw [ambientWord_length]; unfold capRadius; omega)
    apply hd.mono
    rw [ambientWord_length]
    unfold capStepCost capRadius
    omega
  | @step w k D rest ih =>
    intro hl
    let r := capRadius m
    let C := capStepCost m
    have hn : 2*(D.middle.length+D.replacement.length)≤r := by
      have hm := D.middle_length
      have hr := D.replacement_short
      unfold r capRadius
      omega
    have hdlen := D.middle_length
    have horig := congrArg List.length D.original_eq
    simp only [List.length_append] at horig
    have hnew : D.shortenedWord.length=D.before.length+D.replacement.length+D.after.length := by simp [DartShortcut.shortenedWord,Nat.add_assoc]
    have hwhole : (Q.voltage.cover X).Walk b b w :=
      D.original_eq.symm ▸ (D.before_walk.append D.middle_walk).append D.after_walk
    by_cases hcase : D.shortenedWord.length<2 ∨ D.before.length+D.after.length=0
    · have hshort : 2*w.length≤r := by
        rcases hcase with h|h <;> unfold r capRadius <;> omega
      have h := capBary_shortDrawing X r (ambientNull X Q hwhole)
        (by rw [ambientWord_length]; omega) (by rw [ambientWord_length]; exact hshort)
      apply h.mono
      rw [ambientWord_length]
      have hC : 6*w.length≤C := by unfold C capStepCost; omega
      exact hC.trans (by exact Nat.le_mul_of_pos_right _ (by omega))
    · have hnew_draw := ih (by omega)
      let p := ambientWord X Q D.middle
      let q := ambientWord X Q D.replacement
      let t := ambientWord X Q (D.after++D.before)
      have hp := ambientWalk X Q D.middle_walk
      have hq := ambientWalk X Q D.replacement_walk
      have ht := ambientWalk X Q (D.after_walk.append D.before_walk)
      have hpatch := ambientShortcutNull X Q D
      have hshort' : 2*(p.length+q.length)≤r := by
        simp only [p,q,ambientWord_length]
        exact hn
      have hp' : 2≤p.length := by simp [p,hdlen]
      have ht' : 0<t.length := by simp [t]; omega
      have h1 : WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) r))
          (capBaryWord X r (ambientWord X Q D.before++q++ambientWord X Q D.after)) (C*(k+1)) := by
        simpa only [DartShortcut.shortenedWord,ambientWord_append,p,q,r,C] using hnew_draw
      rw [List.append_assoc,capBaryWord_append,capBaryWord_append] at h1
      have h2 := h1.append_swap
      have h3 : WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) r))
          (capBaryWord X r (q++t)) (C*(k+1)) := by
        simpa only [t,ambientWord_append,capBaryWord_append,List.append_assoc] using h2
      have h4 := bary_restore X r hp hq ht hp' ht'
        (by simpa only [p,q] using hpatch) hshort' (C*(k+1)) h3
      have h5 : WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) r))
          (capBaryWord X r (ambientWord X Q D.middle)++capBaryWord X r (ambientWord X Q D.after)++
            capBaryWord X r (ambientWord X Q D.before)) (C*(k+1)+10*(p.length+q.length)+8) := by
        simpa only [p,t,ambientWord_append,capBaryWord_append,List.append_assoc] using h4
      have h6 := h5.append_swap
      have hcost : 10*(p.length+q.length)+8≤C := by
        change 2*(p.length+q.length)≤capRadius m at hshort'
        unfold C capStepCost
        omega
      have hc : C*(k+1)+10*(p.length+q.length)+8≤C*(k+1+1) := by
        calc
          _ ≤ C*(k+1)+C := by omega
          _ = C*(k+1+1) := by ring
      have h7 := h6.mono hc
      rw [D.original_eq,ambientWord_append,ambientWord_append,capBaryWord_append,capBaryWord_append]
      simpa only [List.append_assoc,C,r] using h7

include Q in
/-- Any null word in the local state is actually filled in the
ambient cap complex with a uniform area bound of order r times its
length, where the radius is explicitly linear in the thinness bound. -/
theorem stateNull_coarseDrawing (a : V) (w : List (Dart (StateEdge X S)))
    (hw : (stateComplex X S).PathRel a a w []) (hl : 2≤w.length) :
    WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) (capRadius m)))
      (capBaryWord X (capRadius m) (w.map (stateCellMap X S).dart)) (capStepCost m*(w.length+1)) := by
  obtain ⟨z,k,hz,hproj,hk,⟨H⟩⟩ := ThinVoltageCertificate.baseNull_shorteningChain (X:=X) (Q:=Q) a w hw
  have hd := shorteningChain_drawing X Q H (by omega)
  have hproj' : ambientWord X Q z=w.map (stateCellMap X S).dart := by rw [ambientWord,hproj]
  rw [hproj'] at hd
  exact hd.mono (Nat.mul_le_mul_left _ (by omega))

end
end RandomThresholds.LocalGlobal
