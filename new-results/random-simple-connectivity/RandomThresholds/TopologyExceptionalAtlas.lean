import RandomThresholds.TopologyAtlasDefects
import RandomThresholds.TopologyAtlasSanitize

/-! Exceptional original triangles are explicitly erased and charged in the sharp actual near-surface atlas. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)
noncomputable local instance exceptionalAtlasInst1 : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst2 : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance exceptionalAtlasInst3 : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst4 (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetFace c) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst5 (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst6 (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst7 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst8 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst9 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance exceptionalAtlasInst10 (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance exceptionalAtlasInst11 (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.UnaffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance exceptionalAtlasInst12 (c : (X.seamCut Q).SheetClass)
    (f : (X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :
    Fintype ((X.generalSheet Q he c).capped.FanRole
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces f) :=
  Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst13 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedF Q he c) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst14 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedV Q he c) := Fintype.ofFinite _
noncomputable local instance exceptionalAtlasInst15 (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedE Q he c) := Fintype.ofFinite _

def seamExceptionalFaces : Set F := {f | ∃ i,(X.boundary f i).1∈Q}

theorem seamExceptionalFaces_count :
    Nat.card (X.seamExceptionalFaces Q)≤Nat.card (X.SeamSideCopy Q) := by
  classical
  let inj (f : X.seamExceptionalFaces Q) : X.SeamSideCopy Q :=
    ⟨(f.1,Classical.choose f.2),Classical.choose_spec f.2⟩
  apply Nat.card_le_card_of_injective inj
  intro a b h
  exact Subtype.ext (congrArg (fun u : X.SeamSideCopy Q=>u.1.1) h)

variable {L : Type} [DecidableEq L] (lab : (X.seamCut Q).NormalVertex→L) (test : F→Finset L)
variable (hTest : ∀ f : F,((X.seamCut Q).normalize.faceVertexSet f).image lab=test f)
variable (hInj : Function.Injective test)
variable (hE : ∀ a b : X.SeamSplitEdge Q,
  (X.seamCut Q).degree a≠1 → (X.seamCut Q).degree b≠1 →
    (X.seamCut Q).normalize.ParallelEndpoints a b→a=b)

include he hq hTest hInj hE in
/-- Strong literal atlas: all original faces incident with any cut
side are erased, hence every unmarked surviving origin has all sides
of degree two. The exceptional charge fits within the same explicit
near-surface constants, including the enlarged lost set. -/
theorem literal_atlas_exceptional_sanitized (q R : ℕ) (hc : X.DualConnected)
    (h : X.AtlasDefectBounds Q q R) :
    ∃ U : LiteralSphereAtlas test,
      U.vertexCount test≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount test≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount test≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange test=Set.range lab ∧
      (∀ i f a,U.original i f=some a→∀ j,(X.boundary a j).1∉Q ∧ X.degree (X.boundary a j).1=2) := by
  classical
  rcases h with ⟨hR,hV,hB,hD,hM,hχ,hEcount⟩
  obtain ⟨T,hTV,hTF,hTL,hTA,hRange⟩ :=
    X.literal_atlas_singular Q he hq lab test hTest hInj hE hc
  obtain ⟨hs,hf,hg,hCost⟩ := X.near_surface_atlas_numeric Q he hq q R hR hV hB hD hM hχ hEcount
  let U := T.sanitize test (X.seamExceptionalFaces Q)
  have hUV := T.sanitize_vertexCount test (X.seamExceptionalFaces Q)
  have hUF := T.sanitize_faceCount test (X.seamExceptionalFaces Q)
  have hUL := T.sanitize_lost_count test (X.seamExceptionalFaces Q)
  have hUR := T.sanitize_labelRange test (X.seamExceptionalFaces Q)
  have hBad := X.seamExceptionalFaces_count Q
  have hA := U.auxCount_bound test
  have hT : R≤nearSurfaceRoleBound q R := by simp [nearSurfaceRoleBound]
  change U.vertexCount test=T.vertexCount test at hUV
  change U.faceCount test=T.faceCount test at hUF
  change Nat.card U.lost≤Nat.card T.lost+Nat.card (X.seamExceptionalFaces Q) at hUL
  change U.labelRange test=T.labelRange test at hUR
  refine ⟨U,by omega,by omega,by omega,by omega,hUR.trans hRange,?_⟩
  intro i f a h j
  have hn : a∉X.seamExceptionalFaces Q :=
    T.sanitize_origin_not_bad test (X.seamExceptionalFaces Q) i f a h
  have hn' : (X.boundary a j).1∉Q := fun hj=>hn ⟨j,hj⟩
  exact ⟨hn',hq _ hn'⟩

end TriComplex
end RandomThresholds
