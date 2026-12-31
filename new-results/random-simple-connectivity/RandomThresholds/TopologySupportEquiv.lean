import RandomThresholds.TopologyTerminalCollapse

/-! Actual support relabelings preserve genuine degrees, dual connectivity,
and normalized vertex multiplicities, hence selective closed-core
density conditions. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex

variable {V E F W D H : Type*} {X : TriComplex V E F} {Y : TriComplex W D H}

/-- Actual bijective cellular relabeling. -/
structure SupportCellEquiv (X : TriComplex V E F) (Y : TriComplex W D H) where
  vertex : V ≃ W
  edge : E ≃ D
  face : F ≃ H
  endpoint_comm : ∀ e b, Y.endpoint (edge e) b = vertex (X.endpoint e b)
  boundary_comm : ∀ f i, Y.boundary (face f) i =
    (edge (X.boundary f i).1,(X.boundary f i).2)

namespace SupportCellEquiv
variable (g : X.SupportCellEquiv Y)

def cellMap : X.CellMap Y where
  vertex := g.vertex
  edge := g.edge
  face := g.face
  endpoint_comm := g.endpoint_comm
  boundary_comm := g.boundary_comm

def symm : Y.SupportCellEquiv X where
  vertex := g.vertex.symm
  edge := g.edge.symm
  face := g.face.symm
  endpoint_comm e b := by
    apply g.vertex.injective
    rw [Equiv.apply_symm_apply,← g.endpoint_comm,Equiv.apply_symm_apply]
  boundary_comm f i := by
    have H := g.boundary_comm (g.face.symm f) i
    rw [Equiv.apply_symm_apply] at H
    apply Prod.ext
    · exact g.edge.injective (by simpa using (congrArg Prod.fst H).symm)
    · exact (congrArg Prod.snd H).symm

def normalEquiv : X.NormalVertex ≃ Y.NormalVertex where
  toFun := g.cellMap.normalMap
  invFun := g.symm.cellMap.normalMap
  left_inv v := by
    induction v using Quotient.inductionOn with
    | _ d =>
      rcases d with ⟨e,b⟩
      change X.normalEndpoint (g.edge.symm (g.edge e)) b = X.normalEndpoint e b
      rw [Equiv.symm_apply_apply]
  right_inv v := by
    induction v using Quotient.inductionOn with
    | _ d =>
      rcases d with ⟨e,b⟩
      change Y.normalEndpoint (g.edge (g.edge.symm e)) b = Y.normalEndpoint e b
      rw [Equiv.apply_symm_apply]

theorem incident_iff (e : E) (f : F) : Y.incident (g.edge e) (g.face f) ↔ X.incident e f :=
  g.cellMap.incident_map_iff g.edge.injective e f

theorem degree_eq [Fintype F] [Fintype H] (e : E) :
    Y.degree (g.edge e) = X.degree e := by
  classical
  let P := {f : F // X.incident e f}
  let Q := {f : H // Y.incident (g.edge e) f}
  let φ : P ≃ Q := {
    toFun := fun f => ⟨g.face f.1,(g.incident_iff e f.1).mpr f.2⟩
    invFun := fun f => ⟨g.face.symm f.1,(g.incident_iff e _).mp (by rw [g.face.apply_symm_apply]; exact f.2)⟩
    left_inv := fun f => Subtype.ext (g.face.symm_apply_apply f.1)
    right_inv := fun f => Subtype.ext (g.face.apply_symm_apply f.1) }
  simpa [P,Q,Fintype.card_subtype,degree] using (Fintype.card_congr φ).symm

include g in
theorem dualConnected (h : X.DualConnected) : Y.DualConnected := by
  obtain ⟨⟨f⟩,hf⟩ := h
  have hh {f g' : F} (H : Relation.EqvGen X.FaceAdj f g') :
      Relation.EqvGen Y.FaceAdj (g.face f) (g.face g') := by
    induction H with
    | rel f g' H =>
      obtain ⟨e,h₁,h₂⟩ := H
      exact .rel _ _ ⟨g.edge e,(g.incident_iff e f).mpr h₁,(g.incident_iff e g').mpr h₂⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine ⟨⟨g.face f⟩,?_⟩
  intro f g'
  simpa using hh (hf (g.face.symm f) (g.face.symm g'))

end SupportCellEquiv

/-- Canonical normalized Euler characteristic, independent of choices
of finite instances. -/
noncomputable def normalizedChi (X : TriComplex V E F) : ℤ :=
  (Nat.card X.NormalVertex : ℤ) - Nat.card E + Nat.card F

theorem normalizedChi_equiv (g : X.SupportCellEquiv Y) : Y.normalizedChi = X.normalizedChi := by
  simp only [normalizedChi,Nat.card_congr g.normalEquiv,Nat.card_congr g.edge,Nat.card_congr g.face]

theorem normalizedChi_eq_chi [Fintype X.NormalVertex] [Fintype E] [Fintype F] :
    X.normalizedChi = X.normalize.chi := by simp [normalizedChi,chi,Nat.card_eq_fintype_card]

section PureRelabel
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Restricting a face family and then taking a pure support gives the
same genuine cell complex as taking its image face support directly. -/
def restrictSupportRelabel (P : Set F) (Q : Set P) :
    ((X.restrictFaces P).supportComplex Q).SupportCellEquiv
      (X.supportComplex (faceImage P Q)) where
  vertex := X.supportVertexImageEquiv P Q
  edge := X.supportEdgeImageEquiv P Q
  face := faceImageEquiv P Q
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

/-- Every pure support of an actual free collapse is the corresponding
original pure support, with exactly the same actual cell identities. -/
def FreePair.collapseSupportRelabel (p : X.FreePair) (P : Set p.FKeep) :
    (p.collapse.supportComplex P).SupportCellEquiv
      (X.supportComplex (faceImage {f | f ≠ p.face} P)) where
  vertex := p.collapse_supportVertexEquiv P
  edge := p.collapse_supportEdgeEquiv P
  face := faceImageEquiv {f | f ≠ p.face} P
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

end PureRelabel
end TriComplex
end RandomThresholds
