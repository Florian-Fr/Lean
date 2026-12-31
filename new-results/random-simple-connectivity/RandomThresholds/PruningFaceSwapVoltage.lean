import RandomThresholds.PruningVoltageExtendFree

/-! Face-only changes with actual mutual relator redundancy preserve
the path groups and all exact deck voltages. This applies to verified
cap swaps, without assuming homology implies path equivalence. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
variable {V E F H G : Type*} [Group G]
variable (X : TriComplex V E F) (Y : TriComplex V E H)

structure SameSkeleton where
  endpoints : X.endpoint = Y.endpoint

namespace SameSkeleton
variable {X Y} (h : X.SameSkeleton Y)
include h

theorem start_eq (d : Dart E) : X.start d = Y.start d := congrFun (congrFun h.endpoints d.1) d.2
theorem finish_eq (d : Dart E) : X.finish d = Y.finish d := h.start_eq d.rev

theorem symm : Y.SameSkeleton X := ⟨h.endpoints.symm⟩

theorem walk {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) : Y.Walk a b w := by
  induction hw with
  | nil => exact .nil _
  | cons d hp ih =>
    rw [h.start_eq]
    apply Walk.cons
    rwa [← h.finish_eq]

omit h in
/-- Every actual X-triangle is an actual null loop in Y. -/
def FaceRelations (_h : X.SameSkeleton Y) : Prop := ∀ f : F, Y.PathRel (X.start (X.boundary f 0))
  (X.start (X.boundary f 0)) (X.faceWord f) []

/-- Mutual actual triangle relator redundancy implies equality of all
path equivalence relations on the common actual edge words. -/
theorem pathRel (hr : h.FaceRelations) {a b : V} {w z : List (Dart E)}
    (hp : X.PathRel a b w z) : Y.PathRel a b w z := by
  induction hp with
  | refl h' => exact .refl (h.walk h')
  | spur d =>
    rw [h.start_eq]
    exact .spur _
  | triangle f => exact hr f
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

def mapClass (hr : h.FaceRelations) {a b : V} : X.WordClass a b → Y.WordClass a b :=
  Quotient.lift (fun w => WordClass.mk (h.walk w.2)) (fun _ _ he => WordClass.sound (h.pathRel hr he))

/-- True actual group isomorphism for a face-only change with mutual
actual null boundary relations. The maps preserve every edge word. -/
def wordEquiv (hr : h.FaceRelations) (hs : h.symm.FaceRelations) (a : V) :
    X.WordClass a a ≃* Y.WordClass a a where
  toFun := h.mapClass hr
  invFun := h.symm.mapClass hs
  left_inv u := by induction u using Quotient.inductionOn with | _ u => rfl
  right_inv u := by induction u using Quotient.inductionOn with | _ u => rfl
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u => induction v using Quotient.inductionOn with | _ v => rfl

variable (ψ : E → G) (hψ : ∀ f : H, wordValue ψ (Y.faceWord f) = 1)
include hψ

/-- Voltage consistency on the old faces follows from actual relator
nullity in the new complex (no homological boundary approximation). -/
theorem voltage_face (hr : h.FaceRelations) (f : F) :
    wordValue ψ (X.faceWord f) = 1 :=
  Y.wordValue_pathRel ψ hψ (hr f)

/-- The exact same deck voltage is faithful/surjective at all stages of
actual mutually redundant face changes. -/
theorem voltage_eval_bijective (hr : h.FaceRelations) (hs : h.symm.FaceRelations) (a : V)
    (hb : Function.Bijective (Y.evalClass ψ hψ (a := a) (b := a))) :
    Function.Bijective (X.evalClass ψ (h.voltage_face ψ hψ hr) (a := a) (b := a)) := by
  have he : X.evalClass ψ (h.voltage_face ψ hψ hr) (a := a) (b := a) =
      Y.evalClass ψ hψ ∘ h.wordEquiv hr hs a := by
    funext u
    induction u using Quotient.inductionOn with
    | _ u => rfl
  rw [he]
  exact hb.comp (h.wordEquiv hr hs a).bijective

end SameSkeleton

#print axioms SameSkeleton.wordEquiv
#print axioms SameSkeleton.voltage_eval_bijective
end RandomThresholds.TriComplex
