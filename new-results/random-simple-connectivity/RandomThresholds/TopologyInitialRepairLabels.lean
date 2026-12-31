import RandomThresholds.TopologyInitialRepairSums

/-! Actual inherited labels and lost original faces of the initial singular seam-chart repair. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.UnaffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass)
    (f : (X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :
    Fintype ((X.generalSheet Q he c).capped.FanRole
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces f) :=
  Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedF Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedV Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedE Q he c) := Fintype.ofFinite _

variable {L : Type} [DecidableEq L] (lab : (X.seamCut Q).NormalVertex → L)

noncomputable def generalSheetDefault (c : (X.seamCut Q).SheetClass) :
    (X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c :=
  (X.generalSheet Q he c).corner ⟨Classical.choose (Quotient.exists_rep c),
    Classical.choose_spec (Quotient.exists_rep c)⟩ 0

noncomputable def initialSheetLabel (c : (X.seamCut Q).SheetClass) :
    X.InitialRepairedV Q he c → L :=
  (X.generalSheet Q he c).initialRepairLabels (fun v => lab v.1)
    (X.generalSheetDefault Q he c)

theorem initialSheetLabel_range :
    Set.range (fun u : Σ c : (X.seamCut Q).SheetClass,X.InitialRepairedV Q he c =>
      X.initialSheetLabel Q he lab u.1 u.2)=Set.range lab := by
  ext a
  constructor
  · rintro ⟨⟨c,u⟩,rfl⟩
    let S := X.generalSheet Q he c
    have h := S.initialRepairLabels_range (fun v => lab v.1) (X.generalSheetDefault Q he c)
    have hh : X.initialSheetLabel Q he lab c u ∈ Set.range (S.initialRepairLabels
      (fun v => lab v.1) (X.generalSheetDefault Q he c)) := ⟨u,rfl⟩
    rw [h] at hh
    obtain ⟨v,hv⟩ := hh
    exact ⟨v.1,hv⟩
  · rintro ⟨v,rfl⟩
    let c := (X.seamCut Q).vertexClass (X.generalSeam_every_edge Q he) v
    exact ⟨⟨c,.inl (.inl ⟨v,rfl⟩)⟩,rfl⟩

noncomputable def initialSheetFaceLabel (c : (X.seamCut Q).SheetClass) :
    X.InitialRepairedF Q he c → Option F
  | .inl f => some (((X.generalSheet Q he c).initialRepairOldEquiv f).1.1)
  | .inr _ => none

theorem initialSheetFaceLabel_some (c : (X.seamCut Q).SheetClass)
    (f : X.InitialRepairedF Q he c) (a : F)
    (h : X.initialSheetFaceLabel Q he c f=some a) :
    ((X.initialRepairedSheet Q he c).faceVertexSet f).image (X.initialSheetLabel Q he lab c) =
      ((X.seamCut Q).normalize.faceVertexSet a).image lab := by
  classical
  rcases f with f|f
  · let S := X.generalSheet Q he c
    let g := S.initialRepairOldEquiv f
    have hg := S.initialRepairOldEquiv.left_inv f
    change S.oldInitialRepairFace g=f at hg
    have ha : g.1.1=a := Option.some.inj h
    rw [← hg]
    change ((X.initialRepairedSheet Q he c).faceVertexSet (.inl (S.oldInitialRepairFace g))).image
      (S.initialRepairLabels (fun v => lab v.1) (X.generalSheetDefault Q he c)) = _
    rw [S.initialRepairLabels_old_face,← ha]
    ext t
    simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨(X.seamCut Q).normalize.corner g.1.1 j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨S.corner g.1 j,⟨j,rfl⟩,rfl⟩
  · contradiction

noncomputable def initialSupportLost : Set F := {f |
  let c := (X.seamCut Q).faceClass f
  (⟨f,rfl⟩ : (X.seamCut Q).SheetFace c) ∈ (X.generalSheet Q he c).initialRepairLost}

theorem initialSupportLost_card :
    Nat.card (X.initialSupportLost Q he) ≤
      ∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).initialRepairLost := by
  classical
  let J (c : (X.seamCut Q).SheetClass) := (X.generalSheet Q he c).initialRepairLost
  let f (a : X.initialSupportLost Q he) : Σ c : (X.seamCut Q).SheetClass,J c :=
    ⟨(X.seamCut Q).faceClass a.1,⟨⟨a.1,rfl⟩,a.2⟩⟩
  have H := Nat.card_le_card_of_injective f (fun a b h => Subtype.ext
    (congrArg (fun u : Σ c : (X.seamCut Q).SheetClass,J c => u.2.1.1) h))
  let : ∀ c : (X.seamCut Q).SheetClass,Fintype (J c) := fun c =>
    Fintype.ofInjective Subtype.val Subtype.val_injective
  rw [Nat.card_sigma] at H
  exact H

theorem initialSheetFaceLabel_cover {a : F} (h : a∉X.initialSupportLost Q he) :
    ∃ c : (X.seamCut Q).SheetClass, ∃ f : X.InitialRepairedF Q he c,
      X.initialSheetFaceLabel Q he c f=some a := by
  let c := (X.seamCut Q).faceClass a
  let S := X.generalSheet Q he c
  let b : {f : (X.seamCut Q).SheetFace c // f∉S.initialRepairLost} := ⟨⟨a,rfl⟩,h⟩
  refine ⟨c,.inl (S.oldInitialRepairFace b),?_⟩
  rfl

end TriComplex
end RandomThresholds
