import RandomThresholds.TopologyRepairedLabels

/-! Actual lost original-face and auxiliary chart-face count. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (r : V) (k : ℕ) (i : Fin k)
variable (hd : ∀ e : E, X.degree e=2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b=v)

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfMid r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := instFintypeSum _ _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.halfCut r k i).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.halfCut r k i).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.HalfSheetClass r k i) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetEdge (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedFace := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedVertex := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedEdge := instFintypeSum _ _

variable (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)

abbrev HalfOldFace := X.UnaffectedFace (X.halfSlabEdges r k i) ∅
noncomputable def halfOldFaceSheet (f : X.HalfOldFace r k i) : X.HalfSheetClass r k i :=
  (X.halfCut r k i).faceClass (.inl f)
noncomputable def halfOldFaceInCap (f : X.HalfOldFace r k i) :
    (X.halfSheet r k i he (X.halfOldFaceSheet r k i f)).CappedFace :=
  .inl ⟨.inl f,rfl⟩

/-- The actual original faces lost from the literal chart atlas:
crossing faces already subdivided in the first fan, and old faces
touching the second cut. -/
noncomputable def halfRepairedLost : Set F := {a |
  (∃ f : X.HalfAffected r k i, f.1=a) ∨
    ∃ f : X.HalfOldFace r k i, f.1=a ∧
      X.halfOldFaceInCap r k i he f ∈
        (X.halfSheet r k i he (X.halfOldFaceSheet r k i f)).capped.capRepairLost
          (Q (X.halfOldFaceSheet r k i f) : Set _)}

theorem halfRepairedLost_card :
    Nat.card (X.halfRepairedLost r k i he Q) ≤
      Nat.card (X.HalfAffected r k i)+
      (∑ c : X.HalfSheetClass r k i,Nat.card ((X.halfSheet r k i he c).capped.capRepairLost (Q c : Set _))) := by
  classical
  let J (c : X.HalfSheetClass r k i) := (X.halfSheet r k i he c).capped.capRepairLost (Q c : Set _)
  let B := X.HalfAffected r k i ⊕ (Σ c : X.HalfSheetClass r k i,J c)
  let label : B → Option F := fun u => match u with
    | .inl f => some f.1
    | .inr ⟨_,f⟩ => match f.1 with
      | .inl g => match g.1 with
        | .inl a => some a.1
        | .inr _ => none
      | .inr _ => none
  let inj : X.halfRepairedLost r k i he Q → B := fun a =>
    if h : ∃ f : X.HalfAffected r k i,f.1=a.1 then
      .inl (Classical.choose h)
    else
      let H := a.2.resolve_left h
      let f := Classical.choose H
      .inr ⟨X.halfOldFaceSheet r k i f,⟨X.halfOldFaceInCap r k i he f,(Classical.choose_spec H).2⟩⟩
  have hinj (a : X.halfRepairedLost r k i he Q) : label (inj a)=some a.1 := by
    unfold inj
    split
    · rename_i h
      exact congrArg some (Classical.choose_spec h)
    · rename_i h
      exact congrArg some (Classical.choose_spec (a.2.resolve_left h)).1
  have H := Nat.card_le_card_of_injective inj (fun a b e =>
    Subtype.ext (Option.some.inj ((hinj a).symm.trans ((congrArg label e).trans (hinj b)))))
  let : ∀ c : X.HalfSheetClass r k i, Fintype (J c) := fun c =>
    Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (Σ c : X.HalfSheetClass r k i,J c) := Fintype.ofFinite _
  change Nat.card (X.halfRepairedLost r k i he Q) ≤ Nat.card
      (X.HalfAffected r k i ⊕ (Σ c : X.HalfSheetClass r k i,J c)) at H
  rw [Nat.card_sum] at H
  have hsum : Nat.card (Σ c : X.HalfSheetClass r k i,J c) =
      ∑ c : X.HalfSheetClass r k i,Nat.card (J c) := by
    exact Nat.card_sigma
  rw [hsum] at H
  exact H

/-- Every old face outside the bounded lost set has a literal chart
representative with its original face label. -/
theorem halfRepairedFaceLabel_cover {a : F} (ha : a ∉ X.halfRepairedLost r k i he Q) :
    ∃ c : X.HalfSheetClass r k i, ∃ f : X.HalfRepairedF r k i he Q c,
      X.halfRepairedFaceLabel r k i he Q c f=some a := by
  classical
  have hA : a ∉ ({f | f ∈ (∅ : Set F) ∨ ∃ j, (X.boundary f j).1 ∈ X.halfSlabEdges r k i} : Set F) := by
    intro h
    exact ha (Or.inl ⟨⟨a,h⟩,rfl⟩)
  let u : X.HalfOldFace r k i := ⟨a,hA⟩
  let c := X.halfOldFaceSheet r k i u
  let C := (X.halfSheet r k i he c).capped
  let g := X.halfOldFaceInCap r k i he u
  have hg : g ∉ C.capRepairLost (Q c : Set _) := by
    intro h
    exact ha (Or.inr ⟨u,rfl,h⟩)
  let b := C.oldCapRepairFace (Q c : Set _) ⟨g,hg⟩
  refine ⟨c,.inl b,?_⟩
  rfl

end TriComplex
end RandomThresholds
