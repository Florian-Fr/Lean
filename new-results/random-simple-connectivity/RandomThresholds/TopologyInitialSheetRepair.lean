import RandomThresholds.TopologyInitialSeamBudget

/-! Repair, close and simplify every actual normalized weak sheet
without losing more than the controlled boundary roles. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _
noncomputable abbrev generalSheet (c : (X.seamCut Q).SheetClass) :=
  (X.seamCut Q).sheet (X.generalSeam_every_edge Q he) c
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryEdge := Fintype.ofFinite _

noncomputable abbrev initialRepairedSheet (c : (X.seamCut Q).SheetClass) :=
  (X.generalSheet Q he c).capped.fanSubdivision
    (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces

abbrev InitialRepairedV (c : (X.seamCut Q).SheetClass) :=
  (X.generalSheet Q he c).capped.FanVertex
    (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces
abbrev InitialRepairedE (c : (X.seamCut Q).SheetClass) :=
  (X.generalSheet Q he c).capped.FanEdge
    (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces
abbrev InitialRepairedF (c : (X.seamCut Q).SheetClass) :=
  (X.generalSheet Q he c).capped.FanFace
    (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces

noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.UnaffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass)
    (f : (X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :
    Fintype ((X.generalSheet Q he c).capped.FanRole
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces f) :=
  Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedF Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedV Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedE Q he c) := Fintype.ofFinite _

include hq in
theorem generalSheet_capped_degree (c : (X.seamCut Q).SheetClass) :
    ∀ e,(X.generalSheet Q he c).capped.degree e=2 := by
  let Z := X.seamCut Q
  let hz := X.generalSeam_every_edge Q he
  let S := X.generalSheet Q he c
  have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
    rw [Z.sheet_degree hz]
    exact X.seamCut_degree_one_or_two Q hq e.1
  exact S.capped_degree_two (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
    hp (Z.sheet_connected_links hz)

include hq in
theorem initialRepairedSheet_geometry (c : (X.seamCut Q).SheetClass)
    (hE : ∀ a b : (X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c,
      (X.generalSheet Q he c).degree a≠1 → (X.generalSheet Q he c).degree b≠1 →
        (X.generalSheet Q he c).ParallelEndpoints a b → a=b)
    (hF : (X.generalSheet Q he c).SimpleFaces) :
    (X.initialRepairedSheet Q he c).SimpleEdges ∧ (X.initialRepairedSheet Q he c).SimpleFaces ∧
    (X.initialRepairedSheet Q he c).GraphConnected ∧
    (∀ e : X.InitialRepairedE Q he c,(X.initialRepairedSheet Q he c).degree e=2) ∧
    (∀ e : X.InitialRepairedE Q he c, ∃ f j, ((X.initialRepairedSheet Q he c).boundary f j).1=e) ∧
    (∀ v : X.InitialRepairedV Q he c, ∃ e b,(X.initialRepairedSheet Q he c).endpoint e b=v) ∧
    (∀ d e : Dart (X.InitialRepairedE Q he c),
      (X.initialRepairedSheet Q he c).start d=(X.initialRepairedSheet Q he c).start e →
        (X.initialRepairedSheet Q he c).linkSetoid.r d e) := by
  classical
  let Z := X.seamCut Q
  let hz := X.generalSeam_every_edge Q he
  let S := X.generalSheet Q he c
  let Y := S.capped
  let A := S.initialRepairEdges
  let B := S.initialRepairFaces
  let U := X.initialRepairedSheet Q he c
  have heS := Z.sheet_every_edge hz (c:=c)
  have hvS := Z.sheet_every_vertex hz (c:=c)
  have hD := S.capped_dualConnected heS (Z.sheet_dualConnected hz c)
  have hcd := X.generalSheet_capped_degree Q he hq c
  have hev (e : S.CappedEdge) : ∃ f j,(Y.boundary f j).1=e := by
    obtain ⟨a,b,_,hh⟩ := Y.exists_dual_endpoints hcd e
    exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
  have hvY := S.capped_every_vertex hvS
  have hconnY := S.capped_connected_germs (Z.sheet_linkEquiv hz (c:=c))
  have hsimp := S.initialRepair_simple hE hF
  have hUd (e : Y.FanEdge A B) : U.degree e=2 := by
    rcases e with e|(⟨e,b⟩|⟨f,p⟩)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact Y.fan_radial_degree A B f p
  refine ⟨hsimp.1,hsimp.2,Y.fan_graph_connected A B hD hev hvY,hUd,?_,?_,?_⟩
  · exact Y.fan_every_edge A B hev
  · exact Y.fan_every_vertex A B hvY
  · exact Y.fan_connected_germs A B hconnY hev

end TriComplex
end RandomThresholds
