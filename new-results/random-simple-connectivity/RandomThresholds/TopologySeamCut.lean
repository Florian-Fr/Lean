import RandomThresholds.TopologyGluingMarks

/-! Actual splitting along an arbitrary chosen set of seams (including
branch and mismatched degree-two sides), with every cut incidence
retaining its own edge identity. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype F]
variable (Q : Set E)
open Classical

abbrev KeptSeamEdge := {e : E // e ∉ Q}
abbrev SeamSideCopy := {q : F × Fin 3 // (X.boundary q.1 q.2).1 ∈ Q}
abbrev SeamSplitEdge := (KeptSeamEdge Q) ⊕ (X.SeamSideCopy Q)

def seamProjection : (X.SeamSplitEdge Q) → E
  | .inl e => e.1
  | .inr q => (X.boundary q.1.1 q.1.2).1

/-- The edge record assigned to each genuine side of a genuine face. -/
noncomputable def seamSide (f : F) (i : Fin 3) : (X.SeamSplitEdge Q) :=
  if h : (X.boundary f i).1 ∉ Q then
    .inl ⟨(X.boundary f i).1,h⟩ else .inr ⟨(f,i),not_not.mp h⟩

@[simp] theorem seamProjection_side (f : F) (i : Fin 3) :
    (X.seamProjection Q) ((X.seamSide Q) f i) = (X.boundary f i).1 := by
  unfold seamSide
  split <;> rfl

noncomputable def seamBoundary (f : F) (i : Fin 3) : Dart (X.SeamSplitEdge Q) :=
  ((X.seamSide Q) f i,(X.boundary f i).2)

/-- The unnormalized actual triangular-cell model after cutting all branch
edges into separate incidences. -/
noncomputable def seamCut : TriComplex V (X.SeamSplitEdge Q) F where
  endpoint e b := X.endpoint ((X.seamProjection Q) e) b
  endpoint_ne e := X.endpoint_ne ((X.seamProjection Q) e)
  boundary := (X.seamBoundary Q)
  cyclic f i := by simpa [seamBoundary] using X.cyclic f i
  edge_inj f := by
    intro i j h
    apply X.edge_inj f
    have h' := congrArg (X.seamProjection Q) h
    simpa [seamBoundary] using h'
  corner_inj f := by
    intro i j h
    apply X.corner_inj f
    simpa [seamBoundary] using h

/-- Projection of the split model preserves every genuine face and its
boundary incidence. -/
noncomputable def seamCut_projection : (X.seamCut Q).CellMap X where
  vertex := id
  edge := (X.seamProjection Q)
  face := id
  endpoint_comm _ _ := rfl
  boundary_comm f i := by
    change X.boundary f i = ((X.seamProjection Q) ((X.seamSide Q) f i), (X.boundary f i).2)
    rw [X.seamProjection_side Q]

/-- Actual incidence of an uncut degree-two edge is unchanged. -/
theorem seamCut_uncut_incident (e : (KeptSeamEdge Q)) (f : F) :
    (X.seamCut Q).incident (.inl e) f ↔ X.incident e.1 f := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,by
      have hh := congrArg (X.seamProjection Q) hi
      change (X.seamProjection Q) ((X.seamSide Q) f i) = e.1 at hh
      rwa [X.seamProjection_side Q] at hh⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    change (X.seamSide Q) f i = .inl e
    have hdeg : (X.boundary f i).1 ∉ Q := hi ▸ e.2
    unfold seamSide
    simp only [dite_eq_left hdeg, Sum.inl.injEq]
    exact Subtype.ext hi

/-- Each cut edge copy lies in exactly its originating actual triangle. -/
theorem seamCut_copy_incident (q : (X.SeamSideCopy Q)) (f : F) :
    (X.seamCut Q).incident (.inr q) f ↔ f = q.1.1 := by
  constructor
  · rintro ⟨i,hi⟩
    change (X.seamSide Q) f i = .inr q at hi
    unfold seamSide at hi
    split at hi
    · cases hi
    · have hq := congrArg (fun z : (X.SeamSplitEdge Q) => match z with
        | .inl _ => none
        | .inr t => some t.1.1) hi
      exact Option.some.inj hq
  · intro hf
    subst f
    refine ⟨q.1.2,?_⟩
    change (X.seamSide Q) q.1.1 q.1.2 = .inr q
    unfold seamSide
    simp only [dite_eq_right (not_not_intro q.2)]

theorem seamCut_uncut_degree (e : (KeptSeamEdge Q)) :
    (X.seamCut Q).degree (.inl e) = X.degree e.1 := by
  classical
  unfold degree
  simp only [X.seamCut_uncut_incident Q e]

theorem seamCut_copy_degree (q : (X.SeamSideCopy Q)) :
    (X.seamCut Q).degree (.inr q) = 1 := by
  classical
  unfold degree
  simp only [X.seamCut_copy_incident Q]
  have h : (Finset.univ.filter (fun f : F => f = q.1.1)) = {q.1.1} := by ext f; simp
  rw [h,Finset.card_singleton]

/-- Every actual cut edge belongs to one or two triangles, and exactly
the copies are free edges. -/
theorem seamCut_degree_one_or_two (hq : ∀ e : E, e ∉ Q → X.degree e = 2) (e : (X.SeamSplitEdge Q)) :
    (X.seamCut Q).degree e = 1 ∨ (X.seamCut Q).degree e = 2 := by
  cases e with
  | inl e => exact Or.inr ((X.seamCut_uncut_degree Q e).trans (hq e.1 e.2))
  | inr q => exact Or.inl (X.seamCut_copy_degree Q q)

theorem seamCut_normalized_degree (e : (X.SeamSplitEdge Q)) :
    (X.seamCut Q).normalize.degree e = (X.seamCut Q).degree e := rfl

/-- The actual cut normalized surface model has precisely the intended
edge degree distribution. -/
theorem normalized_seamCut_degree (hq : ∀ e : E, e ∉ Q → X.degree e = 2) (e : (X.SeamSplitEdge Q)) :
    (X.seamCut Q).normalize.degree e = 1 ∨ (X.seamCut Q).normalize.degree e = 2 :=
  X.seamCut_degree_one_or_two Q hq e

end TriComplex
end RandomThresholds
