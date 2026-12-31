import RandomThresholds.PruningNormalizeIdem
import RandomThresholds.TopologySurfaceEuler

/-! Actual normalized connected components are either pure
edge-dual-connected triangular components or graph-only single-edge
components. The proof uses the genuine germ quotient, not a pure
connectivity assumption on the original vertex graph. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph
variable {V E F : Type*} (X : TriComplex V E F)

def faceReachEdge (f : F) (e : E) : Prop :=
  ∃ g : F, Relation.EqvGen X.FaceAdj f g ∧ X.incident e g

theorem faceReachEdge_coface (f g : F) {e k : E} (he : X.incident e g)
    (hk : X.incident k g) (h : X.faceReachEdge f e) : X.faceReachEdge f k := by
  obtain ⟨t,ht,het⟩ := h
  exact ⟨g,Relation.EqvGen.trans _ _ _ ht (Relation.EqvGen.rel _ _ ⟨e,het,he⟩),hk⟩

theorem faceReachEdge_link (f : F) {d e : Dart E} (h : X.linkSetoid.r d e) :
    X.faceReachEdge f d.1 ↔ X.faceReachEdge f e.1 := by
  induction h with
  | refl _ => rfl
  | rel d e h =>
    obtain ⟨g,i,rfl,rfl⟩ := h
    exact ⟨X.faceReachEdge_coface f g ⟨i,rfl⟩ ⟨i+1,rfl⟩,
      X.faceReachEdge_coface f g ⟨i+1,rfl⟩ ⟨i,rfl⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The face-dual component's edge membership descends to the actual
normalized vertex germ quotient. -/
def faceReachVertex (f : F) : X.NormalVertex → Prop :=
  Quotient.lift (fun d => X.faceReachEdge f d.1)
    (fun _ _ h => propext (X.faceReachEdge_link f h))

theorem faceReachVertex_adj (f : F) {u v : X.NormalVertex}
    (h : X.normalize.dartGraph.Adj u v) : X.faceReachVertex f u ↔ X.faceReachVertex f v := by
  obtain ⟨d,rfl,rfl⟩ := h
  rfl

theorem faceReachVertex_reach (f : F) {u v : X.NormalVertex}
    (h : X.normalize.dartGraph.Reachable u v) : X.faceReachVertex f u ↔ X.faceReachVertex f v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h w ih => exact (X.faceReachVertex_adj f h).trans ih

theorem normalized_edge_in_faceReach (f : F) (e : E)
    (he : X.normalize.componentEdge e = X.normalize.componentFace f) :
    X.faceReachEdge f e := by
  have hr := ConnectedComponent.exact he.symm
  have h := X.faceReachVertex_reach f hr
  exact h.mp ⟨f,Relation.EqvGen.refl _,⟨0,rfl⟩⟩

theorem normalized_faceReach_sameComponent (f g : F)
    (h : Relation.EqvGen X.FaceAdj f g) : X.normalize.componentFace f = X.normalize.componentFace g := by
  induction h with
  | refl _ => rfl
  | rel f g h =>
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    rw [← X.normalize.component_side f i,← X.normalize.component_side g j]
    exact congrArg X.normalize.componentEdge (hi.trans hj.symm)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem normalized_component_pure (c : X.normalize.GraphComponent) (f : X.normalize.ComponentF c)
    (e : X.normalize.ComponentE c) : ∃ g, (X.NormComponent c).incident e g := by
  obtain ⟨g,hg,⟨j,hj⟩⟩ := X.normalized_edge_in_faceReach f.1 e.1 (e.2.trans f.2.symm)
  have hgc := (X.normalized_faceReach_sameComponent f.1 g hg).symm.trans f.2
  exact ⟨⟨g,hgc⟩,⟨j,Subtype.ext hj⟩⟩

/-- A dual-face chain between two actual faces of one normalized
connected component stays in that actual component, including all
shared edge labels. -/
theorem component_faceReach_lift (c : X.normalize.GraphComponent) {f g : F}
    (h : Relation.EqvGen X.FaceAdj f g) (hf : X.normalize.componentFace f = c)
    (hg : X.normalize.componentFace g = c) :
    Relation.EqvGen (X.NormComponent c).FaceAdj ⟨f,hf⟩ ⟨g,hg⟩ := by
  induction h with
  | refl _ => exact .refl _
  | rel f g h =>
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    have he : X.normalize.componentEdge e = c := by
      rw [← hi]
      change X.normalize.componentEdge (X.normalize.boundary f i).1 = c
      rw [X.normalize.component_side]
      exact hf
    exact .rel _ _ ⟨⟨e,he⟩,⟨i,Subtype.ext hi⟩,⟨j,Subtype.ext hj⟩⟩
  | symm _ _ _ ih => exact .symm _ _ (ih hg hf)
  | trans f g k h₁ h₂ ih₁ ih₂ =>
    have hmid := (X.normalized_faceReach_sameComponent f g h₁).symm.trans hf
    exact .trans _ _ _ (ih₁ hf hmid) (ih₂ hmid hg)

theorem normComponent_dualConnected (c : X.normalize.GraphComponent)
    (hf : Nonempty (X.normalize.ComponentF c)) : (X.NormComponent c).DualConnected := by
  refine ⟨hf,?_⟩
  intro f g
  obtain ⟨t,ht,he⟩ := X.normalized_edge_in_faceReach f.1 (X.boundary g.1 0).1
    ((X.normalize.component_side g.1 0).trans (g.2.trans f.2.symm))
  have hfg : Relation.EqvGen X.FaceAdj f.1 g.1 :=
    .trans _ _ _ ht (.rel _ _ ⟨_,he,⟨0,rfl⟩⟩)
  exact X.component_faceReach_lift c hfg f.2 g.2

#print axioms normalized_component_pure
#print axioms normComponent_dualConnected
end RandomThresholds.TriComplex
