import RandomThresholds.TopologyHalfChartBudget

/-! Actual inherited labels at every genuinely old corner of capped
charts; all old faces survive seam cuts, and auxiliary caps are
explicitly identifiable. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
section Seam
variable {A B C T : Type} (S : TriComplex A B C) (Q : Set B)
variable [Fintype C]

noncomputable def seamCapLabel (lab : A → T) (t : T) :
    (S.seamCut Q).normalize.CappedVertex → T
  | .inl v => lab ((S.seamCut Q).normalProjection v)
  | .inr _ => t

theorem seamCapLabel_old_corner (lab : A → T) (t : T) (f : C) (j : Fin 3) :
    S.seamCapLabel Q lab t ((S.seamCut Q).normalize.capped.corner (.inl f) j) =
      lab (S.corner f j) := by
  change lab ((S.seamCut Q).corner f j)=_
  simp [corner,start,seamCut,seamBoundary,seamProjection_side]

theorem seamCapLabel_mem_range (lab : A → T) (t : T)
    (he : ∀ e : B, ∃ f j, (S.boundary f j).1=e)
    (hv : ∀ v : A, ∃ e b, S.endpoint e b=v) :
    Set.range lab ⊆ Set.range (S.seamCapLabel Q lab t) := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨e,b,hv⟩ := hv v
  obtain ⟨f,j,hj⟩ := he e
  obtain ⟨j',h⟩ := S.endpoint_incident_is_corner e b f ⟨j,hj⟩
  refine ⟨(S.seamCut Q).normalize.capped.corner (.inl f) j',?_⟩
  rw [S.seamCapLabel_old_corner Q lab t f j',h,hv]

end Seam

section Half
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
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

/-- Newly introduced vertices carry a chosen old label. Old fan
vertices retain their exact labels through normalization, sheet
restriction and capping. -/
noncomputable def halfFanOldLabel : X.HalfFanV r k i → V
  | .inl v => v
  | .inr _ => r

noncomputable def halfSheetOldLabel (c : X.HalfSheetClass r k i) :
    (X.halfSheet r k i he c).CappedVertex → V
  | .inl v => X.halfFanOldLabel r k i ((X.halfCut r k i).normalProjection v.1)
  | .inr _ => r

theorem halfSheetOldLabel_corner (f : X.HalfFanF r k i) (j : Fin 3) :
    X.halfSheetOldLabel r k i he ((X.halfCut r k i).faceClass f)
      ((X.halfSheet r k i he ((X.halfCut r k i).faceClass f)).capped.corner (.inl ⟨f,rfl⟩) j) =
      X.halfFanOldLabel r k i ((X.halfFan r k i).corner f j) := by
  change X.halfFanOldLabel r k i ((X.halfCut r k i).normalProjection ((X.halfCut r k i).normalize.corner f j))=_
  rw [X.halfCut_vertex_projection_corner r k i f j]

theorem halfSheetOldLabel_unaffected_corner (f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅) (j : Fin 3) :
    X.halfSheetOldLabel r k i he ((X.halfCut r k i).faceClass (.inl f))
      ((X.halfSheet r k i he ((X.halfCut r k i).faceClass (.inl f))).capped.corner (.inl ⟨.inl f,rfl⟩) j) =
      X.corner f.1 j := by
  rw [X.halfSheetOldLabel_corner r k i he]
  rfl

include hv in
theorem halfSheetOldLabel_surjective :
    Function.Surjective (fun u : Σ c : X.HalfSheetClass r k i,(X.halfSheet r k i he c).CappedVertex =>
      X.halfSheetOldLabel r k i he u.1 u.2) := by
  intro v
  have H := X.halfCutVertexMap_surjective r k i he hv
  let t : X.HalfLabelVertex r k i := ⟨.inl v,⟨X.vertexSlab r k i v,by simp [halfFanVertexLevels]⟩⟩
  obtain ⟨a,ha⟩ := H t
  let c := (X.halfCut r k i).vertexClass (X.halfCut_every_edge r k i he) a
  refine ⟨⟨c,.inl ⟨a,rfl⟩⟩,?_⟩
  change X.halfFanOldLabel r k i ((X.halfCut r k i).normalProjection a)=v
  have hh := congrArg Sigma.fst ha
  change (X.halfCut r k i).normalProjection a = Sum.inl v at hh
  rw [hh]
  rfl

/-- Preserve the inherited labels through every second seam cut. -/
noncomputable def halfFinalLabel
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i) :
    ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedVertex → V :=
  (X.halfSheet r k i he c).capped.seamCapLabel (Q c : Set _) (X.halfSheetOldLabel r k i he c) r

theorem halfFinalLabel_unaffected_corner
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅) (j : Fin 3) :
    X.halfFinalLabel r k i he Q ((X.halfCut r k i).faceClass (.inl f))
      (((X.halfSheet r k i he ((X.halfCut r k i).faceClass (.inl f))).capped.seamCut
        (Q ((X.halfCut r k i).faceClass (.inl f)) : Set _)).normalize.capped.corner
        (.inl (.inl ⟨.inl f,rfl⟩)) j) =
      X.corner f.1 j := by
  unfold halfFinalLabel
  rw [seamCapLabel_old_corner]
  exact X.halfSheetOldLabel_unaffected_corner r k i he f j

include hd hv in
theorem halfFinalLabel_surjective
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge) :
    Function.Surjective (fun u : Σ c : X.HalfSheetClass r k i,
      ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedVertex =>
      X.halfFinalLabel r k i he Q u.1 u.2) := by
  intro v
  obtain ⟨⟨c,w⟩,hw⟩ := X.halfSheetOldLabel_surjective r k i he hv v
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
  have heC (e : S.CappedEdge) : ∃ f j, (C.boundary f j).1=e := by
    obtain ⟨a,b,_,hh⟩ := C.exists_dual_endpoints hcd e
    exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
  have hvC := S.capped_every_vertex hvS
  have H := C.seamCapLabel_mem_range (Q c : Set _) (X.halfSheetOldLabel r k i he c) r heC hvC
  obtain ⟨w',hw'⟩ := H ⟨w,hw⟩
  exact ⟨⟨c,w'⟩,hw'⟩

/-- The only chart faces not explicitly designated genuine original
faces are fan descendants and cap faces. -/
noncomputable def halfFinalFaceLabel
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i) :
    ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedFace → Option F
  | .inl (.inl f) => match f.1 with
    | .inl f => some f.1
    | .inr _ => none
  | _ => none

theorem halfFinalFaceLabel_some_corner
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i)
    (f : ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedFace)
    (a : F) (h : X.halfFinalFaceLabel r k i he Q c f = some a) (j : Fin 3) :
    X.halfFinalLabel r k i he Q c
      (((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.capped.corner f j) =
      X.corner a j := by
  rcases f with (⟨f,hc⟩|f)|f
  · rcases f with f|f
    · subst c
      have h' : f.1=a := Option.some.inj h
      rw [← h']
      exact X.halfFinalLabel_unaffected_corner r k i he Q f j
    · contradiction
  · contradiction
  · contradiction

noncomputable def halfFinalGenuineFaceEquiv
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge) :
    {u : Σ c : X.HalfSheetClass r k i,
      ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.CappedFace //
      (X.halfFinalFaceLabel r k i he Q u.1 u.2).isSome} ≃
      X.UnaffectedFace (X.halfSlabEdges r k i) ∅ where
  toFun u := by
    rcases u with ⟨⟨c,((⟨f,hc⟩|f)|f)⟩,h⟩
    · rcases f with f|f
      · exact f
      · contradiction
    · contradiction
    · contradiction
  invFun f := ⟨⟨(X.halfCut r k i).faceClass (.inl f),.inl (.inl ⟨.inl f,rfl⟩)⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨c,((⟨f,hc⟩|f)|f)⟩,h⟩
    · rcases f with f|f
      · subst c
        rfl
      · contradiction
    · contradiction
    · contradiction
  right_inv := fun _ => rfl

end Half
end TriComplex
end RandomThresholds
