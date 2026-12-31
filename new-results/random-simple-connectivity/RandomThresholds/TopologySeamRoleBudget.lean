import RandomThresholds.TopologyHalfSlabPlanarize

/-! Actual cap and vertex-role budget for literal seam cuts. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f : F, X.incident e f)
variable (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
variable (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)

noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex := Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryEdge := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryVertex := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryComponent := Fintype.ofFinite _

theorem seamSideCopy_card (hd : ∀ e : E, X.degree e=2) :
    Nat.card (X.SeamSideCopy Q) = 2*Nat.card Q := by
  have h := X.closed_seamCut_edge_count Q hd
  have he' : Nat.card (KeptSeamEdge Q)+Nat.card Q=Nat.card E := by
    have H := Fintype.card_subtype_compl (fun e : E => e ∈ Q)
    have hle : Nat.card Q ≤ Nat.card E := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    simp only [← Nat.card_eq_fintype_card] at H
    change Nat.card (KeptSeamEdge Q) = Nat.card E-Nat.card Q at H
    omega
  change Nat.card (KeptSeamEdge Q ⊕ X.SeamSideCopy Q) = _ at h
  rw [Nat.card_sum] at h
  omega

noncomputable def seamBoundaryEdgeEquiv :
    (X.seamCut Q).normalize.BoundaryEdge ≃ X.SeamSideCopy Q where
  toFun e := match h : e.1 with
    | .inl a => False.elim (by
      have H := e.2
      rw [h, X.seamCut_normalized_degree Q, X.seamCut_uncut_degree Q, hd] at H
      omega)
    | .inr a => a
  invFun a := ⟨.inr a,by rw [X.seamCut_normalized_degree Q, X.seamCut_copy_degree Q]⟩
  left_inv := by
    intro e
    rcases e with ⟨e,h⟩
    rcases e with a|a
    · rw [X.seamCut_normalized_degree Q, X.seamCut_uncut_degree Q, hd] at h
      omega
    · rfl
  right_inv := fun _ => rfl

include hd in
theorem seam_boundaryEdge_card :
    Nat.card (X.seamCut Q).normalize.BoundaryEdge=2*Nat.card Q :=
  (Nat.card_congr (X.seamBoundaryEdgeEquiv Q hd)).trans (X.seamSideCopy_card Q hd)

include hd he hv hconn in
theorem seam_normalized_vertex_budget :
    Nat.card (X.seamCut Q).NormalVertex + Nat.card (X.SeamTouched Q) =
      Nat.card V + 2*Nat.card Q := by
  have h := X.closed_seamCut_normalizedChi_exact Q hd he hv hconn
  unfold normalizedChi chi at h
  simp only [← Nat.card_eq_fintype_card] at h
  rw [X.closed_seamCut_edge_count Q hd] at h
  omega

include hd he hv hconn in
/-- The literal cut cap adds at most four vertex roles and two cap
faces per old seam edge. All original faces remain individually
represented before optional fan subdivision. -/
theorem seam_cap_vertex_face_budget :
    Nat.card ((X.seamCut Q).normalize.CappedVertex) ≤ Nat.card V+4*Nat.card Q ∧
    Nat.card ((X.seamCut Q).normalize.CappedFace) = Nat.card F+2*Nat.card Q := by
  have hv' := X.seam_normalized_vertex_budget Q hd he hv hconn
  have hb := X.seam_boundaryEdge_card Q hd
  let Z := (X.seamCut Q).normalize
  have hc : Nat.card Z.BoundaryComponent ≤ Nat.card Z.BoundaryEdge := by
    let f : Z.BoundaryEdge → Z.BoundaryComponent := fun e => Z.component (Z.boundaryEndpoint e false)
    have hf : Function.Surjective f := by
      intro c
      obtain ⟨v,rfl⟩ := Quotient.mk_surjective c
      obtain ⟨e,b,h⟩ := v.2
      refine ⟨e,?_⟩
      have hh : Z.boundaryEndpoint e b = v := Subtype.ext h
      cases b
      · exact congrArg Z.component hh
      · exact (Z.component_edge e).trans (congrArg Z.component hh)
    exact Nat.card_le_card_of_surjective f hf
  change Nat.card Z.BoundaryEdge=2*Nat.card Q at hb
  constructor
  · change Nat.card ((X.seamCut Q).NormalVertex ⊕ Z.BoundaryComponent) ≤ _
    rw [Nat.card_sum]
    omega
  · change Nat.card (F ⊕ Z.BoundaryEdge)=_
    rw [Nat.card_sum,hb]

end TriComplex
end RandomThresholds
