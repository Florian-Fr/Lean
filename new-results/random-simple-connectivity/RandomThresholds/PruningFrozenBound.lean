import RandomThresholds.PruningFrozen

/-! A frozen component-size budget is intrinsic to its old face labels
and does not change when other components are pruned. When all active
faces have been frozen, it bounds actual normalized terminal blocks. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) {S : FaceState X.incident}
variable (P : FrozenFaces X S)

def FrozenFaces.bounded (M : ℕ) : Prop :=
  ∀ Q : Finset F, Q ⊆ P.faces →
    (∀ f g : {f : F // f ∈ Q},
      Relation.EqvGen (fun f g : {f : F // f ∈ Q} => X.FaceAdj f.1 g.1) f g) →
    Q.card ≤ M

theorem FrozenFaces.bounded_congr {T : FaceState X.incident} (R : FrozenFaces X T)
    (h : R.faces = P.faces) (M : ℕ) (hM : P.bounded X M) : R.bounded X M := by
  intro Q hQ hc
  exact hM Q (h ▸ hQ) hc

theorem FrozenFaces.active_zero_all (hzero : P.active X S = 0) :
    S.faces = P.faces := by
  apply Finset.Subset.antisymm _ P.sub
  intro f hf
  by_contra h
  have H := Finset.mem_sdiff.mpr ⟨hf,h⟩
  rw [Finset.card_eq_zero.mp hzero] at H
  exact Finset.notMem_empty _ H

variable (c : (stateComplex X S).normalize.GraphComponent)

noncomputable def terminalFaceLabels :
    Finset F := by
  classical
  exact Finset.univ.image (fun f : (stateComplex X S).normalize.ComponentF c => f.1.1)

theorem terminalFaceLabels_card :
    (terminalFaceLabels X c).card = Nat.card ((stateComplex X S).normalize.ComponentF c) := by
  classical
  unfold terminalFaceLabels
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  · intro a b h
    exact Subtype.ext (Subtype.ext h)

theorem terminalFaceLabels_subset : terminalFaceLabels X c ⊆ S.faces := by
  classical
  intro f hf
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hf
  exact k.1.2

noncomputable def terminalFaceLabelMap (f : (stateComplex X S).normalize.ComponentF c) :
    {f : F // f ∈ terminalFaceLabels X c} :=
  ⟨f.1.1,by
    classical
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩⟩

theorem terminalFaceLabelMap_surj : Function.Surjective (terminalFaceLabelMap X c) := by
  classical
  intro f
  obtain ⟨k,_,h⟩ := Finset.mem_image.mp f.2
  exact ⟨k,Subtype.ext h⟩

theorem terminalFaceLabelMap_dual (hf : Nonempty ((stateComplex X S).normalize.ComponentF c)) :
    ∀ f g : {f : F // f ∈ terminalFaceLabels X c},
      Relation.EqvGen (fun f g : {f : F // f ∈ terminalFaceLabels X c} => X.FaceAdj f.1 g.1) f g := by
  intro f g
  obtain ⟨f',rfl⟩ := terminalFaceLabelMap_surj X c f
  obtain ⟨g',rfl⟩ := terminalFaceLabelMap_surj X c g
  have H := ((stateComplex X S).normComponent_dualConnected c hf).2 f' g'
  induction H with
  | refl _ => exact .refl _
  | rel f g h =>
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    exact .rel _ _ ⟨e.1.1,⟨i,congrArg (fun e : (stateComplex X S).normalize.ComponentE c => e.1.1) hi⟩,
      ⟨j,congrArg (fun e : (stateComplex X S).normalize.ComponentE c => e.1.1) hj⟩⟩
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem FrozenFaces.component_face_bound (M : ℕ) (hM : P.bounded X M)
    (hzero : P.active X S = 0) (hf : Nonempty ((stateComplex X S).normalize.ComponentF c)) :
    Nat.card ((stateComplex X S).normalize.ComponentF c) ≤ M := by
  rw [← terminalFaceLabels_card X c]
  apply hM
  · rw [← P.active_zero_all X hzero]
    exact terminalFaceLabels_subset X c
  · exact terminalFaceLabelMap_dual X c hf

/-- A pure normalized component has at most three vertices per face.
Every actual vertex is an actual corner of an incident triangle. -/
theorem terminalComponent_vertex_le_three_faces
    (hf : Nonempty ((stateComplex X S).normalize.ComponentF c)) :
    Nat.card ((stateComplex X S).normalize.ComponentV c) ≤
      3 * Nat.card ((stateComplex X S).normalize.ComponentF c) := by
  classical
  let Y := (stateComplex X S).NormComponent c
  have hsurj : Function.Surjective (fun p : (stateComplex X S).normalize.ComponentF c × Fin 3 =>
      Y.corner p.1 p.2) := by
    intro v
    obtain ⟨d,hd⟩ := (stateComplex X S).normComponent_every_vertex_incident c v
    obtain ⟨f,i,hi⟩ := (stateComplex X S).normalized_component_pure c (Classical.choice hf) d.1
    have H : (Y.boundary f i).1 = d.1 := hi
    by_cases h : (Y.boundary f i).2 = d.2
    · exact ⟨(f,i),by exact (congrArg Y.start (Prod.ext H h)).trans hd⟩
    · have h' : (Y.boundary f i).rev = d := Prod.ext H (by cases h₁ : (Y.boundary f i).2 <;> cases h₂ : d.2 <;> simp_all [Dart.rev])
      refine ⟨(f,i+1),?_⟩
      change Y.corner f (i+1) = v
      rw [← Y.corner_finish f i]
      exact (congrArg Y.start h').trans hd
  have h := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_prod] at h
  simpa [Nat.mul_comm] using h

theorem FrozenFaces.component_vertex_bound (M : ℕ) (hM : P.bounded X M)
    (hzero : P.active X S = 0) (hf : Nonempty ((stateComplex X S).normalize.ComponentF c)) :
    Nat.card ((stateComplex X S).normalize.ComponentV c) ≤ 3*M :=
  (terminalComponent_vertex_le_three_faces X c hf).trans
    (Nat.mul_le_mul_left _ (P.component_face_bound X c M hM hzero hf))

#print axioms FrozenFaces.component_face_bound
#print axioms FrozenFaces.component_vertex_bound
end RandomThresholds.Pruning
