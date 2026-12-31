import RandomThresholds.TopologyNearSurfaceAtlas

/-! Exact defect-to-role parameters for strict, margin, small-boundary and rooted minimum-fill supports. -/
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

/-- The exact incidence identities of any actual pure support. -/
theorem normalized_edge_face_defect_identities (hp : ∀ e : E,1≤X.degree e) :
    (Nat.card E : ℤ)=3*Nat.card X.NormalVertex-3*X.normalizedChi+
      X.branchSurplus-X.freeEdges.card ∧
    (Nat.card F : ℤ)=2*Nat.card X.NormalVertex-2*X.normalizedChi+
      X.branchSurplus-X.freeEdges.card := by
  have H := X.pure_branch_surplus_identity hp
  simp only [← Nat.card_eq_fintype_card] at H
  unfold normalizedChi
  omega

/-- For a minimum F2 filling of simple boundary length j, or any
other chi≤1 pure support with at most j free edges, this is the exact
flag defect decomposition appearing in the rooted count. -/
theorem flag_small_boundary_defect_identity (j q : ℕ) (hp : ∀ e : E,1≤X.degree e) :
    (Nat.card E : ℤ)-3*q+j+3=
      X.branchSurplus+3*(Nat.card X.NormalVertex-q : ℤ)+3*(1-X.normalizedChi)+
      (j-X.freeEdges.card : ℤ) := by
  have h := (X.normalized_edge_face_defect_identities hp).1
  omega

theorem lm_small_boundary_defect_identity (j q : ℕ) (hp : ∀ e : E,1≤X.degree e) :
    (Nat.card F : ℤ)-2*q+j+2=
      X.branchSurplus+2*(Nat.card X.NormalVertex-q : ℤ)+2*(1-X.normalizedChi)+
      (j-X.freeEdges.card : ℤ) := by
  have h := (X.normalized_edge_face_defect_identities hp).2
  omega

/-- Common numerical atlas requirements in the four probabilistic
regimes; no asymptotic or unproved constants. -/
def AtlasDefectBounds (q R : ℕ) : Prop :=
  1≤R ∧ Nat.card X.NormalVertex≤q+R ∧ X.branchSurplus≤R ∧
    X.freeEdges.card≤R ∧ Nat.card (X.ExtraSeams Q)≤R ∧
    -(R : ℤ)≤X.normalizedChi ∧ Nat.card E≤3*q+R

theorem flag_small_boundary_atlas_parameters (q j H : ℕ)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤1) (hd : X.freeEdges.card≤j)
    (hH : (Nat.card E : ℤ)-3*q+j+3+Nat.card (X.ExtraSeams Q)≤H) :
    X.AtlasDefectBounds Q q (H+j+1) := by
  have h := X.flag_small_boundary_defect_identity j q hp
  unfold AtlasDefectBounds
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem lm_small_boundary_atlas_parameters (q j H : ℕ)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤1) (hd : X.freeEdges.card≤j)
    (hH : (Nat.card F : ℤ)-2*q+j+2+Nat.card (X.ExtraSeams Q)≤H) :
    X.AtlasDefectBounds Q q (3*H+j+1) := by
  have h := X.lm_small_boundary_defect_identity j q hp
  have hE := (X.normalized_edge_face_defect_identities hp).1
  have hF := (X.normalized_edge_face_defect_identities hp).2
  unfold AtlasDefectBounds
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Strict and margin flag support parameters: the integer margin J
can be zero or positive. H is the upper density surplus above 3q,
including actual mismatch tests. -/
theorem flag_margin_atlas_parameters (q j H J : ℕ)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤2) (hd : X.freeEdges.card≤j)
    (hlo : 3*Nat.card X.NormalVertex≤Nat.card E+J)
    (hhi : Nat.card E+Nat.card (X.ExtraSeams Q)≤3*q+H) :
    X.AtlasDefectBounds Q q (H+J+j+6) := by
  have h := (X.normalized_edge_face_defect_identities hp).1
  unfold AtlasDefectBounds
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem lm_margin_atlas_parameters (q j H J : ℕ)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤2) (hd : X.freeEdges.card≤j)
    (hlo : 2*Nat.card X.NormalVertex≤Nat.card F+J)
    (hhi : Nat.card F+Nat.card (X.ExtraSeams Q)≤2*q+H) :
    X.AtlasDefectBounds Q q (3*(H+J)+j+6) := by
  have hE := (X.normalized_edge_face_defect_identities hp).1
  have hF := (X.normalized_edge_face_defect_identities hp).2
  unfold AtlasDefectBounds
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

variable {L : Type} [DecidableEq L] (lab : (X.seamCut Q).NormalVertex→L) (test : F→Finset L)
variable (hTest : ∀ f : F,((X.seamCut Q).normalize.faceVertexSet f).image lab=test f)
variable (hInj : Function.Injective test)
variable (hE : ∀ a b : X.SeamSplitEdge Q,
  (X.seamCut Q).degree a≠1 → (X.seamCut Q).degree b≠1 →
    (X.seamCut Q).normalize.ParallelEndpoints a b→a=b)

include he hq hTest hInj hE in
/-- All four exact support parameter lemmas feed the same genuine
near-surface atlas construction; this is the actual minimum-support
and merger geometry interface. -/
theorem atlas_of_defect_bounds (q R : ℕ) (hc : X.DualConnected) (h : X.AtlasDefectBounds Q q R) :
    ∃ U : LiteralSphereAtlas test,
      U.vertexCount test≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount test≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount test≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange test=Set.range lab := by
  rcases h with ⟨hR,hV,hB,hD,hM,hχ,hEcount⟩
  exact X.literal_atlas_near_surface Q he hq q R hR hV hB hD hM hχ hEcount lab test hTest hInj hE hc

end TriComplex
end RandomThresholds
