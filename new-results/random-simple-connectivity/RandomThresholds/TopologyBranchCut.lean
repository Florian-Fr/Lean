import RandomThresholds.TopologySurfaceClassify

/-! Actual branch-edge splitting: every degree-two edge remains a single
edge, while every incidence with an edge of other degree becomes its
own edge copy, before genuine vertex-link normalization. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype F]

abbrev UncutEdge := {e : E // X.degree e = 2}
abbrev CutSide := {q : F × Fin 3 // X.degree (X.boundary q.1 q.2).1 ≠ 2}
abbrev SplitEdge := X.UncutEdge ⊕ X.CutSide

def splitProjection : X.SplitEdge → E
  | .inl e => e.1
  | .inr q => (X.boundary q.1.1 q.1.2).1

/-- The edge record assigned to each genuine side of a genuine face. -/
noncomputable def splitSide (f : F) (i : Fin 3) : X.SplitEdge :=
  if h : X.degree (X.boundary f i).1 = 2 then
    .inl ⟨(X.boundary f i).1,h⟩ else .inr ⟨(f,i),h⟩

@[simp] theorem splitProjection_side (f : F) (i : Fin 3) :
    X.splitProjection (X.splitSide f i) = (X.boundary f i).1 := by
  unfold splitSide
  split <;> rfl

noncomputable def splitBoundary (f : F) (i : Fin 3) : Dart X.SplitEdge :=
  (X.splitSide f i,(X.boundary f i).2)

/-- The unnormalized actual triangular-cell model after cutting all branch
edges into separate incidences. -/
noncomputable def branchCut : TriComplex V X.SplitEdge F where
  endpoint e b := X.endpoint (X.splitProjection e) b
  endpoint_ne e := X.endpoint_ne (X.splitProjection e)
  boundary := X.splitBoundary
  cyclic f i := by simpa [splitBoundary] using X.cyclic f i
  edge_inj f := by
    intro i j h
    apply X.edge_inj f
    have h' := congrArg X.splitProjection h
    simpa [splitBoundary] using h'
  corner_inj f := by
    intro i j h
    apply X.corner_inj f
    simpa [splitBoundary] using h

/-- Projection of the split model preserves every genuine face and its
boundary incidence. -/
noncomputable def branchCut_projection : X.branchCut.CellMap X where
  vertex := id
  edge := X.splitProjection
  face := id
  endpoint_comm _ _ := rfl
  boundary_comm f i := by
    change X.boundary f i = (X.splitProjection (X.splitSide f i), (X.boundary f i).2)
    rw [X.splitProjection_side]

/-- Actual incidence of an uncut degree-two edge is unchanged. -/
theorem branchCut_uncut_incident (e : X.UncutEdge) (f : F) :
    X.branchCut.incident (.inl e) f ↔ X.incident e.1 f := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,by
      have hh := congrArg X.splitProjection hi
      change X.splitProjection (X.splitSide f i) = e.1 at hh
      rwa [X.splitProjection_side] at hh⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    change X.splitSide f i = .inl e
    have hdeg : X.degree (X.boundary f i).1 = 2 := hi ▸ e.2
    unfold splitSide
    simp only [dite_eq_left hdeg, Sum.inl.injEq]
    exact Subtype.ext hi

/-- Each cut edge copy lies in exactly its originating actual triangle. -/
theorem branchCut_copy_incident (q : X.CutSide) (f : F) :
    X.branchCut.incident (.inr q) f ↔ f = q.1.1 := by
  constructor
  · rintro ⟨i,hi⟩
    change X.splitSide f i = .inr q at hi
    unfold splitSide at hi
    split at hi
    · cases hi
    · have hq := congrArg (fun z : X.SplitEdge => match z with
        | .inl _ => none
        | .inr t => some t.1.1) hi
      exact Option.some.inj hq
  · intro hf
    subst f
    refine ⟨q.1.2,?_⟩
    change X.splitSide q.1.1 q.1.2 = .inr q
    unfold splitSide
    simp only [dite_eq_right q.2]

theorem branchCut_uncut_degree (e : X.UncutEdge) :
    X.branchCut.degree (.inl e) = 2 := by
  classical
  unfold degree
  simp only [X.branchCut_uncut_incident e]
  exact e.2

theorem branchCut_copy_degree (q : X.CutSide) :
    X.branchCut.degree (.inr q) = 1 := by
  classical
  unfold degree
  simp only [X.branchCut_copy_incident]
  have h : (Finset.univ.filter (fun f : F => f = q.1.1)) = {q.1.1} := by ext f; simp
  rw [h,Finset.card_singleton]

/-- Every actual cut edge belongs to one or two triangles, and exactly
the copies are free edges. -/
theorem branchCut_degree_one_or_two (e : X.SplitEdge) :
    X.branchCut.degree e = 1 ∨ X.branchCut.degree e = 2 := by
  cases e with
  | inl e => exact Or.inr (X.branchCut_uncut_degree e)
  | inr q => exact Or.inl (X.branchCut_copy_degree q)

theorem branchCut_normalized_degree (e : X.SplitEdge) :
    X.branchCut.normalize.degree e = X.branchCut.degree e := rfl

/-- The actual cut normalized surface model has precisely the intended
edge degree distribution. -/
theorem normalized_branchCut_degree (e : X.SplitEdge) :
    X.branchCut.normalize.degree e = 1 ∨ X.branchCut.normalize.degree e = 2 :=
  X.branchCut_degree_one_or_two e

end TriComplex
end RandomThresholds
