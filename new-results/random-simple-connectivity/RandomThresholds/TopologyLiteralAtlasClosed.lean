import RandomThresholds.TopologyOptimizedAtlasFull
import RandomThresholds.TopologyLiteralAtlas

/-! Convert the actual optimized atlas into the literal chart structure. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable (hd : ∀ e : E, X.degree e=2)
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

noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedFace := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedVertex := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedEdge := instFintypeSum _ _

variable (Q : ∀ c : X.HalfSheetClass r k i,Finset (X.halfSheet r k i he c).CappedEdge)
abbrev HalfRepairedE
    (c : X.HalfSheetClass r k i) :=
  ((X.halfSheet r k i he c).capped.seamCapped (Q c : Set _)).FanEdge
    ((X.halfSheet r k i he c).capped.capRepairEdges (Q c : Set _))
    ((X.halfSheet r k i he c).capped.capRepairFaces (Q c : Set _))

noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.HalfRepairedV r k i he Q c) := by
  let C := (X.halfSheet r k i he c).capped
  let Y := C.seamCapped (Q c : Set _)
  let : Fintype (C.SeamSplitEdge (Q c : Set _)) := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).NormalVertex :=
    Fintype.ofSurjective (Quotient.mk (C.seamCut (Q c : Set _)).linkSetoid) Quotient.mk_surjective
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryVertex := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryComponent := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryEdge := Fintype.ofFinite _
  let A := C.capRepairEdges (Q c : Set _)
  let B := C.capRepairFaces (Q c : Set _)
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (MidEdge A) := Fintype.ofFinite _
  exact Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.HalfRepairedE r k i he Q c) := by
  let C := (X.halfSheet r k i he c).capped
  let Y := C.seamCapped (Q c : Set _)
  let : Fintype (C.SeamSplitEdge (Q c : Set _)) := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).NormalVertex :=
    Fintype.ofSurjective (Quotient.mk (C.seamCut (Q c : Set _)).linkSetoid) Quotient.mk_surjective
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryVertex := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryComponent := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryEdge := Fintype.ofFinite _
  let A := C.capRepairEdges (Q c : Set _)
  let B := C.capRepairFaces (Q c : Set _)
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : ∀ f : Y.AffectedFace A B,Fintype (Y.FanRole A B f) := fun _ => Fintype.ofFinite _
  let : Fintype (MidEdge A) := Fintype.ofFinite _
  exact Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.HalfRepairedF r k i he Q c) := by
  let C := (X.halfSheet r k i he c).capped
  let Y := C.seamCapped (Q c : Set _)
  let : Fintype (C.SeamSplitEdge (Q c : Set _)) := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).NormalVertex :=
    Fintype.ofSurjective (Quotient.mk (C.seamCut (Q c : Set _)).linkSetoid) Quotient.mk_surjective
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryVertex := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryComponent := Fintype.ofFinite _
  let : Fintype (C.seamCut (Q c : Set _)).normalize.BoundaryEdge := Fintype.ofFinite _
  let A := C.capRepairEdges (Q c : Set _)
  let B := C.capRepairFaces (Q c : Set _)
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (Y.UnaffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : ∀ f : Y.AffectedFace A B,Fintype (Y.FanRole A B f) := fun _ => Fintype.ofFinite _
  exact Fintype.ofFinite _

noncomputable def halfLiteralAtlas
    (hS : ∀ c : X.HalfSheetClass r k i,
      letI : DecidableEq (X.HalfRepairedV r k i he Q c) := Classical.decEq _
      (X.halfRepaired r k i he Q c).SimpleEdges ∧
      (X.halfRepaired r k i he Q c).SimpleFaces ∧
      (X.halfRepaired r k i he Q c).simplePrecomplex.IsCombinatorialSphere 2) :
    LiteralSphereAtlas X.faceVertexSet where
  Index := X.HalfSheetClass r k i
  Vertex := X.HalfRepairedV r k i he Q
  Edge := X.HalfRepairedE r k i he Q
  Face := X.HalfRepairedF r k i he Q
  finiteIndex := Finite.of_fintype _
  finiteVertex _c := Finite.of_fintype _
  finiteEdge _c := Finite.of_fintype _
  finiteFace _c := Finite.of_fintype _
  cells := X.halfRepaired r k i he Q
  lab := X.halfRepairedLabel r k i he Q
  original := X.halfRepairedFaceLabel r k i he Q
  lost := X.halfRepairedLost r k i he Q
  simpleEdges c := (hS c).1
  simpleFaces c := (hS c).2.1
  sphere c := (hS c).2.2
  good c f a h := X.halfRepairedFaceLabel_some r k i he Q c f a h
  cover _ h := X.halfRepairedFaceLabel_cover r k i he Q h

include hc r hd he hv hconn in
/-- Every actual simple closed normalized triangular cell surface has
a genuine literal spherical atlas with the optimized role budgets. -/
theorem literal_atlas_closed
    (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    ∃ T : LiteralSphereAtlas X.faceVertexSet,
      T.vertexCount X.faceVertexSet ≤ Nat.card V+24*X.planarRoleCost ∧
      T.faceCount X.faceVertexSet ≤ Nat.card F+86*X.planarRoleCost ∧
      Nat.card T.lost ≤ 2*X.planarRoleCost ∧
      T.auxCount X.faceVertexSet ≤ 88*X.planarRoleCost ∧
      T.labelRange X.faceVertexSet=Set.univ := by
  classical
  obtain ⟨k,i,Q,hV,hF',hL,hAux,hSurj,_,_,hS⟩ :=
    X.optimized_labeled_spherical_atlas_full hc r hd he hv hconn hE hF
  let T := X.halfLiteralAtlas r k i he Q hS
  have hVC : T.vertexCount X.faceVertexSet =
      ∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedV r k i he Q c) := by
    unfold LiteralSphereAtlas.vertexCount
    change Nat.card (Σ c : X.HalfSheetClass r k i,X.HalfRepairedV r k i he Q c)=_
    exact Nat.card_sigma
  have hFC : T.faceCount X.faceVertexSet =
      ∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedF r k i he Q c) := by
    unfold LiteralSphereAtlas.faceCount
    change Nat.card (Σ c : X.HalfSheetClass r k i,X.HalfRepairedF r k i he Q c)=_
    exact Nat.card_sigma
  refine ⟨T,by rw [hVC]; exact hV,by rw [hFC]; exact hF',hL,hAux,?_⟩
  ext a
  constructor
  · intro _; trivial
  · intro _; exact hSurj a

end TriComplex
end RandomThresholds
