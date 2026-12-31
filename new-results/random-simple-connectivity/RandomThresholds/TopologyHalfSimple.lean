import RandomThresholds.TopologyChartLabels

/-! Actual half-level cut sheets have simple edge and face sets whenever
the original surface did. A possible pair of copies of a contour edge
is separated by its two different incident slab labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (r : V) (k : ℕ) (i : Fin k)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)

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

include he in
theorem halfCut_simple_edges (hs : X.SimpleEdges) :
    (X.halfCut r k i).normalize.SimpleEdges := by
  classical
  let Y := X.halfFan r k i
  let Q := X.halfContour r k i
  let Z := X.halfCut r k i
  have hY : Y.SimpleEdges := X.fan_simple_edges (X.halfSlabEdges r k i) ∅
    (fun a b _ _ h => hs a b h)
  intro a b h
  have hp : Y.seamProjection Q a=Y.seamProjection Q b := by
    apply hY
    rcases h with h|h
    · exact Or.inl ⟨congrArg Z.normalProjection h.1,congrArg Z.normalProjection h.2⟩
    · exact Or.inr ⟨congrArg Z.normalProjection h.1,congrArg Z.normalProjection h.2⟩
  have hl : X.halfCutEdgeSlab r k i he a=X.halfCutEdgeSlab r k i he b := by
    rcases h with h|h
    · exact congrArg (X.halfCutVertexSlab r k i he) h.1
    · exact congrArg (X.halfCutVertexSlab r k i he) h.1
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (Subtype.ext hp)
  · apply (a.2 _).elim
    change Y.seamProjection Q (.inl a) ∈ Q
    rw [hp]
    exact b.2
  · apply (b.2 _).elim
    change Y.seamProjection Q (.inr a) = Y.seamProjection Q (.inl b) at hp
    change Y.seamProjection Q (.inl b) ∈ Q
    rw [← hp]
    exact a.2
  · let e := Y.seamProjection Q (.inr a)
    let f := a.1.1
    let g := b.1.1
    have hf : Y.incident e f := ⟨a.1.2,rfl⟩
    have hg : Y.incident e g := ⟨b.1.2,hp.symm⟩
    have hfa := X.halfCutEdgeSlab_incident r k i he (.inr a) f
      ((Y.seamCut_copy_incident Q a f).mpr rfl)
    have hgb := X.halfCutEdgeSlab_incident r k i he (.inr b) g
      ((Y.seamCut_copy_incident Q b g).mpr rfl)
    let s := X.halfCutEdgeSlab r k i he (.inr a)
    have hmem : s ∈ X.halfFanVertexLevels r k i (Y.endpoint e true) :=
      X.halfCutVertexSlab_mem r k i he (Z.normalEndpoint (.inr a) true)
    obtain ⟨u,hu,huniq⟩ := X.halfContour_incident_label_unique r k i e a.2 s hmem
    have hfg : f=g := (huniq f ⟨hf,hfa.symm⟩).trans
      (huniq g ⟨hg,hgb.symm.trans hl.symm⟩).symm
    apply congrArg Sum.inr
    apply Subtype.ext
    apply Prod.ext hfg
    apply Y.edge_inj f
    change (Y.boundary f a.1.2).1=(Y.boundary f b.1.2).1
    change (Y.boundary f a.1.2).1=(Y.boundary g b.1.2).1 at hp
    rw [hfg] at hp ⊢
    exact hp

theorem halfCut_simple_faces (hs : X.SimpleEdges) (hf : X.SimpleFaces) :
    (X.halfCut r k i).normalize.SimpleFaces := by
  classical
  let Y := X.halfFan r k i
  let Z := X.halfCut r k i
  have hY : Y.SimpleFaces := X.fan_simple_faces (X.halfSlabEdges r k i) ∅
    (fun a b _ _ h => hs a b h) (fun a b h => Subtype.ext (hf h))
  intro a b hab
  apply hY
  have H (f : X.HalfFanF r k i) : (Z.normalize.faceVertexSet f).image Z.normalProjection = Y.faceVertexSet f := by
    ext v
    simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,(X.halfCut_vertex_projection_corner r k i f j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Z.normalize.corner f j,⟨j,rfl⟩,X.halfCut_vertex_projection_corner r k i f j⟩
  rw [← H a,← H b,hab]

theorem halfSheet_simple_edges (hs : X.SimpleEdges) (c : X.HalfSheetClass r k i) :
    (X.halfSheet r k i he c).SimpleEdges := by
  intro a b h
  apply Subtype.ext
  apply X.halfCut_simple_edges r k i he hs
  rcases h with h|h
  · exact Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
  · exact Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

theorem halfSheet_simple_faces (hs : X.SimpleEdges) (hf : X.SimpleFaces) (c : X.HalfSheetClass r k i) :
    (X.halfSheet r k i he c).SimpleFaces := by
  classical
  let Z := X.halfCut r k i
  let S := X.halfSheet r k i he c
  intro a b hab
  apply Subtype.ext
  apply X.halfCut_simple_faces r k i hs hf
  have H (f : Z.SheetFace c) : (S.faceVertexSet f).image Subtype.val = Z.normalize.faceVertexSet f.1 := by
    ext v
    simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨S.corner f j,⟨j,rfl⟩,rfl⟩
  rw [← H a,← H b,hab]

end TriComplex
end RandomThresholds
