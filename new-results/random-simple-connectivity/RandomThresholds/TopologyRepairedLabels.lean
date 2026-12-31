import RandomThresholds.TopologySimpleChartFamily

/-! Actual simple chart labels and lost original-face certificates,
compatible with the genuine repaired spherical charts. -/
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

/-- A genuine existing old role used as the default label in each chart. -/
noncomputable def halfSheetDefault (c : X.HalfSheetClass r k i) :
    (X.halfSheet r k i he c).CappedVertex :=
  .inl ((X.halfSheet r k i he c).corner
    ⟨Classical.choose (Quotient.exists_rep c),Classical.choose_spec (Quotient.exists_rep c)⟩ 0)

noncomputable def halfRepairedLabel (c : X.HalfSheetClass r k i) :
    X.HalfRepairedV r k i he Q c → V :=
  (X.halfSheet r k i he c).capped.capRepairLabels (Q c : Set _)
    (X.halfSheetOldLabel r k i he c) (X.halfSheetDefault r k i he c)

include hd hv in
theorem halfRepairedLabel_surjective :
    Function.Surjective (fun u : Σ c : X.HalfSheetClass r k i, X.HalfRepairedV r k i he Q c =>
      X.halfRepairedLabel r k i he Q u.1 u.2) := by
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
  have H := C.capRepairLabels_range (Q c : Set _) (X.halfSheetOldLabel r k i he c)
    (X.halfSheetDefault r k i he c) heC hvC
  have hmem : v ∈ Set.range (C.capRepairLabels (Q c : Set _)
      (X.halfSheetOldLabel r k i he c) (X.halfSheetDefault r k i he c)) := by
    rw [H]
    exact ⟨w,hw⟩
  obtain ⟨u,hu⟩ := hmem
  exact ⟨⟨c,u⟩,hu⟩

/-- Face labels are present only on literal surviving genuine old
triangles. All fan descendants and all caps are explicitly auxiliary. -/
noncomputable def halfRepairedFaceLabel (c : X.HalfSheetClass r k i) :
    X.HalfRepairedF r k i he Q c → Option F
  | .inl f =>
    match ((X.halfSheet r k i he c).capped.capRepairOldFace (Q c : Set _) f).1 with
    | .inl g => match g.1 with
      | .inl a => some a.1
      | .inr _ => none
    | .inr _ => none
  | .inr _ => none

/-- Exact original labels of a retained chart face. -/
theorem halfRepairedFaceLabel_some
    (c : X.HalfSheetClass r k i) (f : X.HalfRepairedF r k i he Q c) (a : F)
    (h : X.halfRepairedFaceLabel r k i he Q c f=some a) :
    ((X.halfRepaired r k i he Q c).faceVertexSet f).image (X.halfRepairedLabel r k i he Q c) =
      X.faceVertexSet a := by
  classical
  rcases f with f|f
  · let C := (X.halfSheet r k i he c).capped
    let g := C.capRepairOldFace (Q c : Set _) f
    have hg := (C.capRepairOldEquiv (Q c : Set _)).left_inv f
    change C.oldCapRepairFace (Q c : Set _) g=f at hg
    rw [← hg]
    change ((X.halfRepaired r k i he Q c).faceVertexSet (.inl (C.oldCapRepairFace (Q c : Set _) g))).image
      (C.capRepairLabels (Q c : Set _) (X.halfSheetOldLabel r k i he c) (X.halfSheetDefault r k i he c)) = _
    rw [C.capRepairLabels_old_face]
    change (match g.1 with
      | .inl u => match u.1 with
        | .inl x => some x.1
        | .inr _ => none
      | .inr _ => none) = some a at h
    rcases hg' : g.1 with g'|g'
    · rcases g' with ⟨g',hc⟩
      rcases g' with g'|g'
      · simp only [hg'] at h
        subst c
        have hh := Option.some.inj h
        rw [← hh]
        ext v
        simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨_,⟨j,rfl⟩,rfl⟩
          exact ⟨j,(X.halfSheetOldLabel_unaffected_corner r k i he g' j).symm⟩
        · rintro ⟨j,rfl⟩
          exact ⟨C.corner (.inl ⟨.inl g',rfl⟩) j,⟨j,rfl⟩,
            X.halfSheetOldLabel_unaffected_corner r k i he g' j⟩
      · simp only [hg'] at h
        contradiction
    · simp only [hg'] at h
      contradiction
  · contradiction

end TriComplex
end RandomThresholds
