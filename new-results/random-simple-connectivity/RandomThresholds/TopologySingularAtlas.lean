import RandomThresholds.TopologyInitialRepairLabels
import RandomThresholds.TopologyLiteralAtlasClosed
import RandomThresholds.TopologyLiteralAtlasCompose
import RandomThresholds.TopologyAtlasCauchy

/-! The complete actual geometric atlas of a singular pure support, with its prescribed literal seam cut and coherent original labels. -/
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

noncomputable def singularAtlasGenusBudget : ℕ :=
  (4*(Nat.card (X.SeamSideCopy Q) : ℤ)+3-X.normalizedChi).toNat
noncomputable def singularAtlasCost : ℕ :=
  3*Nat.sqrt (X.singularAtlasGenusBudget Q * (2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q))))+
    10*X.singularAtlasGenusBudget Q

include hq in
theorem initialRepaired_planarCost_sum (hc : X.DualConnected) :
    (∑ c : (X.seamCut Q).SheetClass,(X.initialRepairedSheet Q he c).planarRoleCost) ≤ X.singularAtlasCost Q := by
  classical
  let I := (X.seamCut Q).SheetClass
  let a (c : I) := (X.initialRepairedGenus Q he c).toNat+1
  let b (c : I) := Nat.card (X.InitialRepairedE Q he c)
  have hA := X.initialRepaired_genus_plus_sheet_sum Q he hq hc
  have hB := X.initialRepaired_edge_sum Q he hq
  change (∑ c : I,a c)≤X.singularAtlasGenusBudget Q at hA
  change (∑ c : I,b c)≤2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q)) at hB
  have hC := sum_sqrt_mul_le_sqrt_sum_mul_sum a b
  have hM := Nat.sqrt_le_sqrt (Nat.mul_le_mul hA hB)
  have hEq (c : I) : (X.initialRepairedSheet Q he c).planarRoleCost =
      3*Nat.sqrt (a c*b c)+10*a c := by
    unfold planarRoleCost a b
    rw [X.initialRepairedGenus_eq_chi Q he c]
  rw [show (∑ c : I,(X.initialRepairedSheet Q he c).planarRoleCost)=
      ∑ c : I,(3*Nat.sqrt (a c*b c)+10*a c) from Finset.sum_congr rfl (fun c _ => hEq c)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold singularAtlasCost
  exact Nat.add_le_add (Nat.mul_le_mul_left 3 (hC.trans hM)) (Nat.mul_le_mul_left 10 hA)

variable {L : Type} [DecidableEq L] (lab : (X.seamCut Q).NormalVertex→L)
variable (test : F→Finset L)
variable (hTest : ∀ f : F,((X.seamCut Q).normalize.faceVertexSet f).image lab=test f)
variable (hInj : Function.Injective test)
variable (hE : ∀ a b : X.SeamSplitEdge Q,
  (X.seamCut Q).degree a≠1 → (X.seamCut Q).degree b≠1 →
    (X.seamCut Q).normalize.ParallelEndpoints a b→a=b)

include hE in
theorem generalSheet_kept_simple (c : (X.seamCut Q).SheetClass) :
    ∀ a b : (X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c,
      (X.generalSheet Q he c).degree a≠1 → (X.generalSheet Q he c).degree b≠1 →
        (X.generalSheet Q he c).ParallelEndpoints a b→a=b := by
  let Z := X.seamCut Q
  let hz := X.generalSeam_every_edge Q he
  intro a b ha hb hp
  apply Subtype.ext
  apply hE
  · rw [← Z.sheet_degree hz]
    exact ha
  · rw [← Z.sheet_degree hz]
    exact hb
  · rcases hp with h|h
    · exact Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

include hTest hInj in
theorem generalSheet_faces_simple (c : (X.seamCut Q).SheetClass) :
    (X.generalSheet Q he c).SimpleFaces := by
  classical
  let Z := X.seamCut Q
  let S := X.generalSheet Q he c
  intro a b h
  apply Subtype.ext
  apply hInj
  have hMap (f : Z.SheetFace c) :
      (S.faceVertexSet f).image (fun v => lab v.1)=test f.1 := by
    rw [← hTest f.1]
    ext t
    simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨Z.normalize.corner f.1 j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨S.corner f j,⟨j,rfl⟩,rfl⟩
  rw [← hMap a,← hMap b,h]

include he hq hTest hInj hE in
/-- The actual singular support admits a genuine finite atlas of
literal simple spherical charts with the true square-root overhead.
The only geometric inputs are actual original-label coherence and
simplicity of uncut nonboundary side identities. -/
theorem literal_atlas_singular (hc : X.DualConnected) :
    ∃ U : LiteralSphereAtlas test,
      U.vertexCount test≤Nat.card X.NormalVertex+13*Nat.card (X.SeamSideCopy Q)+24*X.singularAtlasCost Q ∧
      U.faceCount test≤Nat.card F+43*Nat.card (X.SeamSideCopy Q)+86*X.singularAtlasCost Q ∧
      Nat.card U.lost≤Nat.card (X.SeamSideCopy Q)+2*X.singularAtlasCost Q ∧
      U.auxCount test≤44*Nat.card (X.SeamSideCopy Q)+88*X.singularAtlasCost Q ∧
      U.labelRange test=Set.range lab := by
  classical
  let I := (X.seamCut Q).SheetClass
  let P (c : I) := X.initialRepairedSheet Q he c
  let W (c : I) := X.InitialRepairedV Q he c
  let A (c : I) := X.InitialRepairedF Q he c
  let parent (c : I) : A c→Finset (W c) := (P c).faceVertexSet
  have hAtl (c : I) : ∃ T : LiteralSphereAtlas (parent c),
      T.vertexCount (parent c)≤Nat.card (W c)+24*(P c).planarRoleCost ∧
      T.faceCount (parent c)≤Nat.card (A c)+86*(P c).planarRoleCost ∧
      Nat.card T.lost≤2*(P c).planarRoleCost ∧
      T.labelRange (parent c)=Set.univ := by
    let r : W c := .inl (.inl (X.generalSheetDefault Q he c))
    obtain ⟨hsE,hsF,hc',hd',he',hv',hl'⟩ := X.initialRepairedSheet_geometry Q he hq c
      (X.generalSheet_kept_simple Q he hE c)
      (X.generalSheet_faces_simple Q he lab test hTest hInj c)
    obtain ⟨T,hV,hF,hL,_,hRange⟩ := (P c).literal_atlas_closed hc' r hd' he' hv' hl' hsE hsF
    exact ⟨T,hV,hF,hL,hRange⟩
  choose T hV hF hL hRange using hAtl
  let plab := X.initialSheetLabel Q he lab
  let porig := X.initialSheetFaceLabel Q he
  let lost := X.initialSupportLost Q he
  have hGood (c : I) (f : A c) (a : F) (h : porig c f=some a) :
      (parent c f).image (plab c)=test a := by
    rw [← hTest a]
    exact X.initialSheetFaceLabel_some Q he lab c f a h
  have hCover (a : F) (h : a∉lost) : ∃ c f,porig c f=some a :=
    X.initialSheetFaceLabel_cover Q he h
  let U := LiteralSphereAtlas.merge test parent T plab porig lost hGood hCover
  have hvU := LiteralSphereAtlas.merged_vertex_count test parent T plab porig lost hGood hCover
  have hfU := LiteralSphereAtlas.merged_face_count test parent T plab porig lost hGood hCover
  have hlU := LiteralSphereAtlas.mergedLost_count parent T porig lost
  have hlabelU := LiteralSphereAtlas.merged_labelRange test parent T plab porig lost hGood hCover hRange
  have hRoles := X.initialRepairedSheet_total_roles Q he hq
  have hCost := X.initialRepaired_planarCost_sum Q he hq hc
  have hLost := X.initialSupportLost_card Q he
  have hvSum := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hV c)
  have hfSum := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hF c)
  have hlSum := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hL c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hvSum hfSum
  rw [← Finset.mul_sum] at hlSum
  change U.vertexCount test=∑ c : I,(T c).vertexCount (parent c) at hvU
  change U.faceCount test=∑ c : I,(T c).faceCount (parent c) at hfU
  change Nat.card U.lost≤Nat.card lost+∑ c : I,Nat.card (T c).lost at hlU
  change Nat.card lost≤_ at hLost
  change (∑ c : I,Nat.card (W c))≤_ ∧ (∑ c : I,Nat.card (A c))≤_ ∧ _ at hRoles
  change (∑ c : I,(P c).planarRoleCost)≤_ at hCost
  have hVB : U.vertexCount test≤Nat.card X.NormalVertex+13*Nat.card (X.SeamSideCopy Q)+24*X.singularAtlasCost Q := by omega
  have hFB : U.faceCount test≤Nat.card F+43*Nat.card (X.SeamSideCopy Q)+86*X.singularAtlasCost Q := by omega
  have hLB : Nat.card U.lost≤Nat.card (X.SeamSideCopy Q)+2*X.singularAtlasCost Q := by omega
  have hAux := U.auxCount_bound test
  refine ⟨U,hVB,hFB,hLB,by omega,?_⟩
  exact hlabelU.trans (X.initialSheetLabel_range Q he lab)

end TriComplex
end RandomThresholds
