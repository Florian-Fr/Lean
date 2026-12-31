import RandomThresholds.PruningCleanIncidence

/-! Frozen closed components remain in the graph and all their faces
remain present during later pruning. Count only non-frozen active faces;
this avoids erroneously requiring terminal projective planes to vanish. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)
variable (S : FaceState X.incident)

structure FrozenFaces where
  faces : Finset F
  sub : faces ⊆ S.faces
  closed : ∀ f ∈ faces, ∀ e, X.incident e f →
    ∃ g ∈ faces, g ≠ f ∧ X.incident e g

def FrozenFaces.active (P : FrozenFaces X S) : ℕ := (S.faces \ P.faces).card

variable {S} (P : FrozenFaces X S)
variable (R : FreeStep S)

theorem FrozenFaces.disjoint_free : Disjoint P.faces R.remove := by
  apply Finset.disjoint_left.mpr
  intro f hf hr
  obtain ⟨g,hg,hne,hinc⟩ := P.closed f hf (R.pivot f) (R.incident f hr)
  exact hne (R.unique f hr g (P.sub hg) hinc)

def FrozenFaces.afterFree : FrozenFaces X R.reduced where
  faces := P.faces
  sub _f hf := Finset.mem_sdiff.mpr ⟨P.sub hf,fun hr => Finset.disjoint_left.mp (P.disjoint_free X R) hf hr⟩
  closed := P.closed

theorem FrozenFaces.free_active_drop :
    (P.afterFree X R).active X R.reduced + R.remove.card = P.active X S := by
  have h₁ := R.reduced_faces_card
  have h₂ := Finset.card_sdiff_add_card_eq_card P.sub
  have h₃ := Finset.card_sdiff_add_card_eq_card (P.afterFree X R).sub
  change (R.reduced.faces \ P.faces).card + R.remove.card = (S.faces \ P.faces).card
  change (R.reduced.faces \ P.faces).card + P.faces.card = R.reduced.faces.card at h₃
  omega

/-- Frozen faces are untouched by an entire actual schedule, relying
only on the two cofaces inside the frozen set. -/
noncomputable def FrozenFaces.afterSchedule (Q : PruningSchedule S) (n : ℕ) :
    FrozenFaces X (Q.state n) := by
  induction n with
  | zero => exact Q.state_zero.symm ▸ P
  | succ n ih => exact Q.round_reduced n ▸ ih.afterFree X (Q.round n)

theorem FrozenFaces.afterSchedule_faces (Q : PruningSchedule S) (n : ℕ) :
    (P.afterSchedule X Q n).faces = P.faces := by
  induction n with
  | zero =>
    have he (S T : FaceState X.incident) (h : S = T) (P : FrozenFaces X S) :
        (h ▸ P : FrozenFaces X T).faces = P.faces := by cases h; rfl
    exact he S _ Q.state_zero.symm P
  | succ n ih =>
    have he (S T : FaceState X.incident) (h : S = T) (P : FrozenFaces X S) :
        (h ▸ P : FrozenFaces X T).faces = P.faces := by cases h; rfl
    exact (he _ _ (Q.round_reduced n) ((P.afterSchedule X Q n).afterFree X (Q.round n))).trans ih

variable {B : F → E → ℚ} (C : CapSwap S B)

/-- A simultaneous cap exchange preserves a frozen set as long as its
old pivots are active faces. No edge is removed in the face swap. -/
noncomputable def FrozenFaces.afterCap
    (h : Disjoint P.faces C.pivotLabels) : FrozenFaces X C.newState where
  faces := P.faces
  sub f hf := by
    change f ∈ C.newFaces
    rw [C.newFaces_eq]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨P.sub hf,
      fun h' => Finset.disjoint_left.mp h hf h'⟩)
  closed := P.closed

variable [Nonempty E] [Nonempty (OldFace S)]
variable (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))
variable (D : CleanDiskDualData X C)
variable (h : Disjoint P.faces C.pivotLabels)

noncomputable def FrozenFaces.afterCapPhase (n : ℕ) :
    FrozenFaces X (capPhaseEnd X C hB D n) :=
  (P.afterCap X C h).afterSchedule X (capPhaseParallel X C hB D) n

theorem FrozenFaces.cap_active_drop (n : ℕ)
    (hn : ∀ i ∈ C.P, (diskSet X C i).card ≤ n)
    (hthree : ∀ i ∈ C.P, 3 ≤ (C.D i).card) :
    (P.afterCapPhase X C hB D h n).active X (capPhaseEnd X C hB D n) +
      2*C.P.card ≤ P.active X S := by
  have h₁ := capPhase_drop X C hB D n hn hthree
  have h₂ := Finset.card_sdiff_add_card_eq_card P.sub
  let P' := P.afterCapPhase X C hB D h n
  have hfaces : P'.faces = P.faces := (P.afterCap X C h).afterSchedule_faces X
    (capPhaseParallel X C hB D) n
  have h₃ := Finset.card_sdiff_add_card_eq_card P'.sub
  rw [hfaces] at h₃
  change ((capPhaseEnd X C hB D n).faces \ P.faces).card + P.faces.card =
    (capPhaseEnd X C hB D n).faces.card at h₃
  change ((capPhaseEnd X C hB D n).faces \ P'.faces).card + 2*C.P.card ≤
    (S.faces \ P.faces).card
  rw [hfaces]
  omega

/-- Active mass zero means every retained face lies in a genuinely
closed frozen subcomplex, hence no actual current edge is free. -/
theorem FrozenFaces.noFree_of_zero (hzero : P.active X S = 0) :
    ∀ f ∈ S.faces, ∀ e, X.incident e f → ∃ g ∈ S.faces, g ≠ f ∧ X.incident e g := by
  intro f hf e hi
  have he : S.faces \ P.faces = ∅ := Finset.card_eq_zero.mp hzero
  have hp : f ∈ P.faces := by
    by_contra hn
    have hh := Finset.mem_sdiff.mpr ⟨hf,hn⟩
    rw [he] at hh
    exact Finset.notMem_empty _ hh
  obtain ⟨g,hg,hne,hinc⟩ := P.closed f hp e hi
  exact ⟨g,P.sub hg,hne,hinc⟩

#print axioms FrozenFaces.free_active_drop
#print axioms FrozenFaces.cap_active_drop
#print axioms FrozenFaces.noFree_of_zero
end RandomThresholds.Pruning
