import RandomThresholds.PlanarEnumerationCapRepair
namespace RandomThresholds
namespace TriComplex
open Finset Classical
noncomputable section
variable {V E F : Type} (X : TriComplex V E F) [Fintype F] (Q : Set E)

def capRepairLost : Set F := {f | ∃ i, (X.boundary f i).1∈Q}

/-- Exactly the parent faces touching the cut are lost in the final
repair. Other parent triangles remain literally unchanged. -/
theorem cap_repair_affected_old (f : F) :
    ((Sum.inl f : (X.seamCut Q).normalize.CappedFace)∈
      {f | f∈X.capRepairFaces Q ∨ ∃ i, ((X.seamCapped Q).boundary f i).1∈X.capRepairEdges Q}) ↔
      f∈X.capRepairLost Q := by
  change (False ∨ ∃ i, Sum.inl (X.seamSide Q f i)∈X.capRepairEdges Q) ↔
    ∃ i, (X.boundary f i).1∈Q
  simp only [false_or]
  apply exists_congr
  intro i
  unfold seamSide
  split
  · rename_i h
    exact ⟨fun hh => hh.elim,fun hh => (h hh).elim⟩
  · rename_i h
    exact ⟨fun _ => not_not.mp h,fun _ => trivial⟩

/-- Each original lost parent triangle charges to one of its actual
cut-side copies; no two different parents can charge to the same copy. -/
theorem cap_repair_lost_card : Nat.card (X.capRepairLost Q)≤Nat.card (X.SeamSideCopy Q) := by
  let f : X.capRepairLost Q→X.SeamSideCopy Q := fun a =>
    ⟨(a.val,Classical.choose a.property),Classical.choose_spec a.property⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  exact congrArg (fun q : X.SeamSideCopy Q => q.val.1) h

/-- Old vertex labels are propagated through the second fan repair;
new cap centers and private repair vertices have no parent role. -/
noncomputable def capRepairParentVertex :
    (X.seamCapped Q).FanVertex (X.capRepairEdges Q) (X.capRepairFaces Q)→Option V
  | .inl v => X.cappedParentVertex Q v
  | .inr _ => none

/-- Every literal unaffected face in the repaired sheet is exactly one
retained old parent face. -/
noncomputable def capRepairOldFace (f : (X.seamCapped Q).UnaffectedFace
    (X.capRepairEdges Q) (X.capRepairFaces Q)) : {g : F // g∉X.capRepairLost Q} := by
  rcases f with ⟨f,hf⟩
  rcases f with f|f
  · exact ⟨f,fun h => hf ((X.cap_repair_affected_old Q f).mpr h)⟩
  · exact False.elim (hf (Or.inl trivial))

noncomputable def oldCapRepairFace (f : {g : F // g∉X.capRepairLost Q}) :
    (X.seamCapped Q).UnaffectedFace (X.capRepairEdges Q) (X.capRepairFaces Q) :=
  ⟨.inl f.val,fun h => f.property ((X.cap_repair_affected_old Q f.val).mp h)⟩

/-- The actual unchanged fan faces are bijective with retained parent
triangles, so the lost set accounts for every removed parent. -/
noncomputable def capRepairOldEquiv :
    (X.seamCapped Q).UnaffectedFace (X.capRepairEdges Q) (X.capRepairFaces Q) ≃
      {g : F // g∉X.capRepairLost Q} where
  toFun := X.capRepairOldFace Q
  invFun := X.oldCapRepairFace Q
  left_inv := by
    rintro ⟨f,hf⟩
    rcases f with f|f
    · rfl
    · exact False.elim (hf (Or.inl trivial))
  right_inv := by intro f; rfl

/-- The unchanged face preserves exactly its entire parent vertex-label
set through both seam normalization and the second fan. -/
theorem cap_repair_old_face_labels
    (f : {g : F // g∉X.capRepairLost Q}) :
    let Y := X.seamCapped Q
    let Z := Y.fanSubdivision (X.capRepairEdges Q) (X.capRepairFaces Q)
    (Z.faceVertexSet (.inl (X.oldCapRepairFace Q f))).image (X.capRepairParentVertex Q) =
      (X.faceVertexSet f.val).image some := by
  dsimp only
  rw [(X.seamCapped Q).fanFaceVertexSet_old]
  rw [← X.cap_parent_face_set Q f.val]
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,he⟩
    exact ⟨u,hu,he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨Sum.inl u,⟨u,hu,rfl⟩,he⟩

#print axioms cap_repair_lost_card
#print axioms capRepairOldEquiv
#print axioms cap_repair_old_face_labels
end
end TriComplex
end RandomThresholds
