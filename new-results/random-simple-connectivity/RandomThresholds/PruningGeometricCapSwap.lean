import RandomThresholds.PruningCappedPatch

/-! The rational column-exchange cap swap becomes an actual homotopy
face swap once the leaf disks carry their genuine capped-sphere cell
witnesses. Disjointness and distinct cap labels are proved from the
rational independence and old disk support, not assumed separately. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (S : FaceState X.incident)
variable (B : F → E → ℚ) (C : CapSwap S B)

structure CapSwapGeometry where
  patch : ∀ _i : OldFace S, CappedPatch X
  capLabel : ∀ i ∈ C.P, (patch i).g.face (patch i).cap = C.cap i
  pivotLabel : ∀ i ∈ C.P, (patch i).g.face (patch i).pivot = i.1
  facesInjective : ∀ i ∈ C.P, Function.Injective (patch i).g.face
  edgesOld : ∀ i ∈ C.P, ∀ e, (patch i).g.edge e ∈ S.edges
  diskFaces : ∀ i ∈ C.P, ∀ g, g ≠ (patch i).cap →
    ∃ j ∈ C.D i, (patch i).g.face g = j.1

variable (K : CapSwapGeometry X S B C)
variable (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))

theorem CapSwapGeometry.old_disk_faces (i : OldFace S) (hi : i ∈ C.P) :
    ∀ g, g ≠ (K.patch i).cap → (K.patch i).g.face g ∈ S.faces := by
  intro g hg
  obtain ⟨j,_,hj⟩ := K.diskFaces i hi g hg
  exact hj.symm ▸ j.2

include hB
theorem CapSwapGeometry.new_puncture_faces (i : OldFace S) (hi : i ∈ C.P) :
    ∀ g, g ≠ (K.patch i).pivot → (K.patch i).g.face g ∈ C.newState.faces := by
  intro g hg
  by_cases hc : g = (K.patch i).cap
  · subst g
    rw [K.capLabel i hi]
    change C.cap i ∈ C.newFaces
    rw [C.newFaces_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  · obtain ⟨j,hj,hgj⟩ := K.diskFaces i hi g hc
    have hn : j.1 ≠ i.1 := by
      intro h
      exact hg (K.facesInjective i hi (hgj.trans (h.trans (K.pivotLabel i hi).symm)))
    have H : j.1 ∈ ((C.D i).image Subtype.val).erase i.1 :=
      Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
    rw [← C.disk_remaining hB i hi] at H
    exact hgj.symm ▸ (Finset.mem_inter.mp H).2

include K
/-- Every old pivot is null after the simultaneous swap, and every
new cap was null before the swap. Retained face relations are identical.
Thus the actual state swap is a genuine path-group equivalence. -/
theorem CapSwapGeometry.stateSwap : StateSwap X S C.newState where
  sameEdges := rfl
  oldNull := by
    intro f
    by_cases hf : f ∈ C.P
    · have H := (K.patch f).swapFace_null_new X (S := S) (T := C.newState) rfl (K.patch f).pivot
        (K.edgesOld f hf) (K.new_puncture_faces X S B C hB f hf)
        ((K.pivotLabel f hf).symm ▸ f.2)
      -- exact pivot label substitution, retaining original edge identities
      have he : (⟨(K.patch f).g.face (K.patch f).pivot,
          (K.pivotLabel f hf).symm ▸ f.2⟩ : StateFace X S) = f :=
        Subtype.ext (K.pivotLabel f hf)
      rw [he] at H
      exact H
    · let g : StateFace X C.newState :=
        ⟨f.1,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,by simp [CapSwap.newIndex,hf]⟩⟩
      exact PathRel.triangle (X := faceSwapComplex X (S := S) (T := C.newState) (rfl : S.edges = C.newState.edges)) g
  newNull := by
    intro f
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp f.2
    by_cases hp : i ∈ C.P
    · have hlabel : C.cap i = f.1 := by simpa [CapSwap.newIndex,hp] using hi
      have hnew : (K.patch i).g.face (K.patch i).cap ∈ C.newState.faces :=
        (K.capLabel i hp).trans hlabel |>.symm ▸ f.2
      have H := (K.patch i).swapFace_null_old X (S := S) (T := C.newState) rfl (K.patch i).cap
        (K.edgesOld i hp) (K.old_disk_faces X S B C i hp) hnew
      have he : (⟨(K.patch i).g.face (K.patch i).cap,hnew⟩ : StateFace X C.newState) = f :=
        Subtype.ext ((K.capLabel i hp).trans hlabel)
      rw [he] at H
      exact H
    · have hlabel : i.1 = f.1 := by simpa [CapSwap.newIndex,hp] using hi
      have he : (faceSwapComplex X (S := S) (T := C.newState) (rfl : S.edges = C.newState.edges)).boundary f =
          (stateComplex X S).boundary i := by
        funext j
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg (fun k => (X.boundary k j).1) hlabel.symm
        · exact congrArg (fun k => (X.boundary k j).2) hlabel.symm
      change (stateComplex X S).PathRel _ _ _ []
      have H := PathRel.triangle (X := stateComplex X S) i
      simp only [TriComplex.start,faceWord,he]
      exact H

#print axioms CapSwapGeometry.old_disk_faces
#print axioms CapSwapGeometry.stateSwap
end RandomThresholds.Pruning
