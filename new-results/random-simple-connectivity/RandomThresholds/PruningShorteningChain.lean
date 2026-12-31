import RandomThresholds.PruningDartShortening

/-! Iterate exact actual dart replacements. Every step reduces total
length by at least one and supplies a genuinely null projected short
loop. The final loop is also genuinely null and short. This is the
finite patch chain used for coarse local area. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable (X : TriComplex V E F) {S : FaceState X.incident} {m : ℕ}
variable (Q : ThinVoltageCertificate X S m)

inductive ShorteningChain (b : Q.G × V) : List (LiftedDart X Q) → ℕ → Type _
  | short (w : List (LiftedDart X Q)) (hw : (Q.voltage.cover X).Walk b b w)
      (h : w.length < 2*(6*m+1)) : ShorteningChain b w 0
  | step {w : List (LiftedDart X Q)} {k : ℕ} (D : DartShortcut X Q b w)
      (rest : ShorteningChain b D.shortenedWord k) : ShorteningChain b w (k+1)

theorem ThinVoltageCertificate.shorteningChain {b : Q.G × V}
    (w : List (LiftedDart X Q)) (hw : (Q.voltage.cover X).Walk b b w) :
    ∃ k ≤ w.length, Nonempty (ShorteningChain X Q b w k) := by
  have aux (n : ℕ) : ∀ w : List (LiftedDart X Q), w.length = n →
      (Q.voltage.cover X).Walk b b w →
      ∃ k ≤ w.length, Nonempty (ShorteningChain X Q b w k) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hn hw
      by_cases h : w.length < 2*(6*m+1)
      · exact ⟨0,Nat.zero_le _,⟨.short w hw h⟩⟩
      · obtain ⟨D⟩ := Q.dartShortcut X w hw (Nat.le_of_not_gt h)
        have hlt := D.shortened_length
        obtain ⟨k,hk,⟨R⟩⟩ := ih D.shortenedWord.length (by omega) _ rfl D.shortened_walk
        exact ⟨k+1,by omega,⟨.step D R⟩⟩
  exact aux _ w rfl hw

/-- A projected short patch, retaining the actual basepoint and word.
No patch is assumed to be an embedded disk. -/
structure ProjectedPatch where
  base : V
  word : List (Dart (StateEdge X S))
  null : (stateComplex X S).PathRel base base word []
  short : word.length < 4*(6*m+1)

variable {X Q} {b : Q.G × V} {w : List (LiftedDart X Q)} {k : ℕ}

def ShorteningChain.patches : {w : List (LiftedDart X Q)} → {k : ℕ} →
    ShorteningChain X Q b w k → List (ProjectedPatch X (S := S) (m := m))
  | _, _, .short w hw hs =>
    [⟨b.2,projectedWord X Q w,
      (stateComplex X S).project_cover_pathRel Q.voltage.val Q.voltage.faces (Q.null X hw),
      by simp [projectedWord]; omega⟩]
  | _, _, .step D rest =>
    ⟨D.a.2,projectedWord X Q (D.middle ++ reverseWord D.replacement),D.projected_null,
      D.projected_loop_length⟩ :: patches rest

theorem ShorteningChain.patches_length (H : ShorteningChain X Q b w k) :
    H.patches.length = k+1 := by
  induction H with
  | short _ _ _ => rfl
  | step D R ih => simp [patches,ih,Nat.add_comm]

theorem ShorteningChain.patch_total_length (H : ShorteningChain X Q b w k) :
    (H.patches.map fun p => p.word.length).sum ≤ (k+1)*(4*(6*m+1)) := by
  have h : ∀ p ∈ H.patches, p.word.length ≤ 4*(6*m+1) := fun p _ => p.short.le
  have H' : ∀ (l : List (ProjectedPatch X (S := S) (m := m))),
      (l.map fun p => p.word.length).sum ≤ l.length*(4*(6*m+1)) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul]
      have hp := p.short.le
      omega
  rw [← H.patches_length]
  exact H' H.patches

/-- Any genuinely null base word lifts to a closed word of identical
length, and so has the actual finite shortening chain. -/
theorem ThinVoltageCertificate.baseNull_shorteningChain
    (a : V) (w : List (Dart (StateEdge X S)))
    (hw : (stateComplex X S).PathRel a a w []) :
    ∃ (z : List (LiftedDart X Q)) (k : ℕ),
      z.length = w.length ∧ projectedWord X Q z = w ∧
      k ≤ w.length ∧ Nonempty (ShorteningChain X Q (1,a) z k) := by
  let Y := stateComplex X S
  let φ := Q.voltage.val
  let hφ := Q.voltage.faces
  have hv := Y.wordValue_pathRel φ hφ hw
  change wordValue φ w = 1 at hv
  let z := liftWord φ 1 w
  have hz := Y.liftWalk φ hφ hw.valid.1 1
  rw [hv,mul_one] at hz
  have hproj : projectedWord X Q z = w := by
    simp only [projectedWord,z]
    have h (g : Q.G) (u : List (Dart (StateEdge X S))) : (liftWord φ g u).map projectCoverDart = u := by
      induction u generalizing g with
      | nil => rfl
      | cons d u ih => simp [liftWord,ih]
    exact h 1 w
  have hlen : z.length = w.length := by
    have h := congrArg List.length hproj
    simpa [projectedWord] using h
  obtain ⟨k,hk,H⟩ := Q.shorteningChain X z hz
  exact ⟨z,k,hlen,hproj,hlen ▸ hk,H⟩

#print axioms ThinVoltageCertificate.shorteningChain
#print axioms ShorteningChain.patch_total_length
#print axioms ThinVoltageCertificate.baseNull_shorteningChain
end RandomThresholds.Pruning
