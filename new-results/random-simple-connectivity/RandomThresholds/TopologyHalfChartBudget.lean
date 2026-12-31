import RandomThresholds.TopologySeamRoleBudget

/-! Summed actual cap chart role and lost-face overhead for the first
half-integer slab cut. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

section SheetCounts
variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1=e)
variable [Fintype X.NormalVertex]
noncomputable local instance : Fintype X.SheetClass := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetVertex he c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetEdge he c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryEdge := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryComponent := Fintype.ofFinite _

noncomputable def sheetBoundaryEdgeEquiv :
    (Σ c : X.SheetClass,(X.sheet he c).BoundaryEdge) ≃ X.normalize.BoundaryEdge where
  toFun a := ⟨a.2.1.1,by
    have h := a.2.2
    rw [X.sheet_degree he] at h
    exact h⟩
  invFun e := ⟨X.edgeClass he e.1,⟨⟨e.1,rfl⟩,by rw [X.sheet_degree he]; exact e.2⟩⟩
  left_inv := by
    rintro ⟨c,⟨⟨e,hc⟩,hd⟩⟩
    subst c
    rfl
  right_inv := fun _ => rfl

theorem sheet_capped_vertex_count :
    (∑ c : X.SheetClass,Nat.card (X.sheet he c).CappedVertex) =
      Nat.card X.NormalVertex+Nat.card X.normalize.BoundaryComponent := by
  have h := card_fibers (X.vertexClass he)
  have h' : (∑ c : X.SheetClass,Nat.card (X.SheetVertex he c))=Nat.card X.NormalVertex := by
    simpa only [Nat.card_eq_fintype_card] using h
  have hB := Nat.card_congr (X.boundaryComponentSheetEquiv he)
  have hsum : Nat.card (Σ c : X.SheetClass,(X.sheet he c).BoundaryComponent) =
      ∑ c : X.SheetClass,Nat.card (X.sheet he c).BoundaryComponent := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  rw [hsum] at hB
  change (∑ c : X.SheetClass,Nat.card (X.SheetVertex he c ⊕ (X.sheet he c).BoundaryComponent)) = _
  rw [show (∑ c : X.SheetClass,Nat.card (X.SheetVertex he c ⊕ (X.sheet he c).BoundaryComponent)) =
      ∑ c : X.SheetClass,(Nat.card (X.SheetVertex he c) + Nat.card (X.sheet he c).BoundaryComponent) by simp only [Nat.card_sum]]
  rw [Finset.sum_add_distrib,h',← hB]

theorem sheet_capped_face_count :
    (∑ c : X.SheetClass,Nat.card (X.sheet he c).CappedFace) =
      Nat.card F+Nat.card X.normalize.BoundaryEdge := by
  have h := card_fibers X.faceClass
  have h' : (∑ c : X.SheetClass,Nat.card (X.SheetFace c))=Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using h
  have hB := Nat.card_congr (X.sheetBoundaryEdgeEquiv he)
  have hsum : Nat.card (Σ c : X.SheetClass,(X.sheet he c).BoundaryEdge) =
      ∑ c : X.SheetClass,Nat.card (X.sheet he c).BoundaryEdge := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  rw [hsum] at hB
  change (∑ c : X.SheetClass,Nat.card (X.SheetFace c ⊕ (X.sheet he c).BoundaryEdge)) = _
  simp only [Nat.card_sum,Finset.sum_add_distrib]
  rw [h',hB]
end SheetCounts

section Half
variable (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b=v)
variable (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e)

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

include hc hd in
theorem halfContour_card : Nat.card (X.halfContour r k i)=2*Nat.card (X.HalfMid r k i) := by
  rw [← Nat.card_congr (X.halfContourEquiv r k i),X.halfContourRole_card_mid r k i hd]

include hc hd he in
theorem halfSlab_boundary_count :
    Nat.card (X.HalfBoundaryEdge r k i)=4*Nat.card (X.HalfMid r k i) := by
  have H := Nat.card_congr (Equiv.ofBijective (X.halfBoundaryEdgeMap r k i hd he)
    (X.halfBoundaryEdgeMap_bijective hc r k i hd he))
  rw [Nat.card_prod,X.halfContour_card hc r k i hd,show Nat.card Bool=2 by simp] at H
  omega

include hc hd he hv hconn in
theorem halfSlab_normalized_vertex_count :
    Nat.card (X.halfCut r k i).NormalVertex=Nat.card V+4*Nat.card (X.HalfMid r k i) := by
  have H := Nat.card_congr (Equiv.ofBijective (X.halfCutVertexMap r k i he)
    (X.halfCutVertexMap_bijective hc r k i he hd hv hconn))
  rw [X.halfLabelVertex_card hc r k i, X.halfAffected_card hc r k i hd] at H
  omega

include hc hd he hv hconn in
theorem halfSlab_capped_vertex_budget :
    (∑ c : X.HalfSheetClass r k i,Nat.card (X.halfSheet r k i he c).CappedVertex) ≤
      Nat.card V+8*Nat.card (X.HalfMid r k i) := by
  let Z := X.halfCut r k i
  have H := Z.sheet_capped_vertex_count (X.halfCut_every_edge r k i he)
  change (∑ c : X.HalfSheetClass r k i,Nat.card (X.halfSheet r k i he c).CappedVertex) =
    Nat.card Z.NormalVertex+Nat.card Z.normalize.BoundaryComponent at H
  have hB : Nat.card Z.normalize.BoundaryComponent ≤ Nat.card Z.normalize.BoundaryEdge := by
    let S := Z.normalize
    let f : S.BoundaryEdge → S.BoundaryComponent := fun e => S.component (S.boundaryEndpoint e false)
    apply Nat.card_le_card_of_surjective f
    intro c
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective c
    obtain ⟨e,b,h⟩ := v.2
    have hh : S.boundaryEndpoint e b=v := Subtype.ext h
    refine ⟨e,?_⟩
    cases b
    · exact congrArg S.component hh
    · exact (S.component_edge e).trans (congrArg S.component hh)
  have hC := X.halfSlab_boundary_count hc r k i hd he
  have hV := X.halfSlab_normalized_vertex_count hc r k i hd he hv hconn
  change Nat.card Z.normalize.BoundaryEdge=4*Nat.card (X.HalfMid r k i) at hC
  change Nat.card Z.NormalVertex=_ at hV
  omega

include hc hd he in
theorem halfSlab_capped_face_budget :
    (∑ c : X.HalfSheetClass r k i,Nat.card (X.halfSheet r k i he c).CappedFace) ≤
      Nat.card F+10*Nat.card (X.HalfMid r k i) := by
  let Z := X.halfCut r k i
  have H := Z.sheet_capped_face_count (X.halfCut_every_edge r k i he)
  change (∑ c : X.HalfSheetClass r k i,Nat.card (X.halfSheet r k i he c).CappedFace) =
    Nat.card (X.HalfFanF r k i)+Nat.card Z.normalize.BoundaryEdge at H
  have hC := X.halfSlab_boundary_count hc r k i hd he
  change Nat.card Z.normalize.BoundaryEdge=4*Nat.card (X.HalfMid r k i) at hC
  have hR := X.fan_new_face_marks_count (X.halfSlabEdges r k i) ∅
  change Nat.card (Σ f : X.HalfAffected r k i, X.FanRole (X.halfSlabEdges r k i) ∅ f) ≤
      6*Nat.card (X.HalfAffected r k i) at hR
  have hA := X.halfAffected_card hc r k i hd
  have hU : Nat.card (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) ≤ Nat.card F :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hF : Nat.card (X.HalfFanF r k i) ≤ Nat.card F+6*Nat.card (X.HalfMid r k i) := by
    change Nat.card (X.UnaffectedFace (X.halfSlabEdges r k i) ∅ ⊕
      (Σ f : X.HalfAffected r k i, X.FanRole (X.halfSlabEdges r k i) ∅ f)) ≤ _
    rw [Nat.card_sum]
    omega
  omega

include hc hd he hv hconn in
/-- Chart caps produced by the genuine short spherical cuts, with
summed explicit vertex and face overhead. No simple-cell repair or
label recovery is assumed at this stage. -/
theorem halfSlab_final_cap_budget :
    ∃ Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge,
      (∑ c : X.HalfSheetClass r k i,(Q c).card) ≤ (2*k+7)*(2-X.chi).toNat ∧
      (∑ c : X.HalfSheetClass r k i,
        Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedVertex) ≤
        Nat.card V+8*Nat.card (X.HalfMid r k i)+4*((2*k+7)*(2-X.chi).toNat) ∧
      (∑ c : X.HalfSheetClass r k i,
        Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedFace) ≤
        Nat.card F+10*Nat.card (X.HalfMid r k i)+2*((2*k+7)*(2-X.chi).toNat) ∧
      ∀ c : X.HalfSheetClass r k i,
        Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.BoundaryComponent ≤ 1 ∧
        Function.Bijective ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.capped.normalProjection ∧
        Nonempty (TopComb.Nerve.Poly
          ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
          TopComb.TriangulatedSurfaces.WordSpace (TopComb.TriangulatedSurfaces.SurfaceType.orientable 0).word) := by
  classical
  obtain ⟨Q,hQ,hS⟩ := X.halfSlab_short_cut_family hc r k i hd he hv hconn
  have hBudget (c : X.HalfSheetClass r k i) :
      Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedVertex ≤
        Nat.card (X.halfSheet r k i he c).CappedVertex+4*(Q c).card ∧
      Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedFace =
        Nat.card (X.halfSheet r k i he c).CappedFace+2*(Q c).card := by
    let Z := X.halfCut r k i
    let hz := X.halfCut_every_edge r k i he
    let S := X.halfSheet r k i he c
    let C := S.capped
    have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
      rw [Z.sheet_degree hz]
      exact X.halfCut_degrees r k i hd e.1
    have heS := Z.sheet_every_edge hz (c:=c)
    have hvS := Z.sheet_every_vertex hz (c:=c)
    have hl := Z.sheet_connected_links hz (c:=c)
    have hcd := S.capped_degree_two heS hvS hp hl
    have hev (e : S.CappedEdge) : ∃ f : S.CappedFace, C.incident e f := by
      obtain ⟨a,b,_,hh⟩ := C.exists_dual_endpoints hcd e
      exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
    have hvC (v : S.CappedVertex) : ∃ d : Dart S.CappedEdge, C.start d=v := by
      obtain ⟨e,b,h⟩ := S.capped_every_vertex hvS v
      exact ⟨(e,b),h⟩
    have hcC := S.capped_connected_germs (Z.sheet_linkEquiv hz (c:=c))
    have H := C.seam_cap_vertex_face_budget (Q c : Set _) hcd hev hvC hcC
    have hh : Nat.card (↑(Q c) : Set S.CappedEdge)=(Q c).card := by simp
    rw [hh] at H
    exact H
  have hv1 := X.halfSlab_capped_vertex_budget hc r k i hd he hv hconn
  have hf1 := X.halfSlab_capped_face_budget hc r k i hd he
  have hv2 := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (hBudget c).1)
  have hf2 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => (hBudget c).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hv2 hf2
  refine ⟨Q,hQ,?_,?_,hS⟩
  · omega
  · omega

end Half
end TriComplex
end RandomThresholds
