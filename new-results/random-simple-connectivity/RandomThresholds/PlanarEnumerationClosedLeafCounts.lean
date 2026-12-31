import RandomThresholds.PlanarEnumerationClosedLeafSupport
import TopComb.TriangulatedSurfaces.Numbers
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open TopComb TopComb.TriangulatedSurfaces
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)} {b : IrredBlock V} {lab : V→Fin n}
variable (P : CleanLabelledPatchK K b.sphere lab)
local instance closedLeafCountE : Fintype (OriginalEdge K) := Fintype.ofFinite _
local instance closedLeafCountF : Fintype (OriginalTriangle K) := Fintype.ofFinite _

theorem leaf_patch_edge_card : Nat.card (PatchE b.sphere)=3*(b.weight+1) := by
  have ht : IsTriangulatedSurface b.sphere := by
    apply isTriangulatedSurface_iff.mpr
    refine ⟨Set.toFinite _,b.sphere_isSphere.isClosedWeakPseudomanifold,?_⟩
    intro v hv
    have hl : (link b.sphere {v}).IsCombinatorialSphere 1 := by
      simpa using b.sphere_isSphere.link_isCombinatorialSphere hv (by simp)
    exact TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex (by decide) hl
  have h := ht.two_mul_faceCount_one
  rw [block_faceCount_two] at h
  have hcard : Nat.card (PatchE b.sphere)=b.sphere.faceCount 1 := by
    change ({f : Finset V | f∈b.sphere ∧ f.card=2}:Set (Finset V)).ncard=_
    rw [AlgebraicShifting.faceCount_eq_ncard_faces]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq,SetChain.faces,mem_augFaces]
    constructor
    · exact fun h=>⟨Or.inr h.1,h.2⟩
    · rintro ⟨he|hm,hc⟩
      · simp [he] at hc
      · exact ⟨hm,hc⟩
  rw [hcard]
  have hv := block_vertices_ge_four b
  unfold IrredBlock.weight
  omega

omit [Fintype V] in
theorem leaf_patch_boundary_card : ({e : PatchE b.sphere | e.val⊆b.root}:Set _).ncard=3 := by
  let A : Set (PatchE b.sphere) := {e | e.val⊆b.root}
  have he : Subtype.val '' A = ↑(b.root.powersetCard 2) := by
    ext f
    constructor
    · rintro ⟨e,he,rfl⟩
      exact mem_powersetCard.mpr ⟨he,e.property.2⟩
    · intro hf
      obtain ⟨hf,hc⟩:=mem_powersetCard.mp hf
      exact ⟨⟨f,(b.sphere.isRelLowerSet_faces b.root_mem).2 hf (card_pos.mp (by omega)),hc⟩,hf,rfl⟩
  change A.ncard=_
  rw [←Set.ncard_image_of_injective _ Subtype.val_injective,he,Set.ncard_coe_finset,card_powersetCard,b.root_card]
  decide

def leafInternalEdges : Set (OriginalEdge K) := P.labels.edge '' {e : PatchE b.sphere | ¬e.val⊆b.root}

theorem leafInternalEdges_card : (leafInternalEdges P).ncard=3*b.weight := by
  rw [leafInternalEdges,Set.ncard_image_of_injective _ P.edge_inj]
  change ({e : PatchE b.sphere | e.val⊆b.root}:Set _)ᶜ.ncard=_
  rw [Set.ncard_compl,leaf_patch_boundary_card,leaf_patch_edge_card]
  omega

variable (S : Set (OriginalTriangle K)) (D : ClosedLeafSupport P S)
include D
def leafEdgeSet (T : Set (OriginalTriangle K)) : Set (OriginalEdge K) :=
  {e | ∃ f∈T,(originalTriComplex K).incident e f}

omit [Fintype V] in
theorem leaf_edgeSet_sdiff :
    leafEdgeSet S \ leafEdgeSet (leafReplacement P S)=leafInternalEdges P := by
  ext e
  constructor
  · rintro ⟨⟨f,hf,hinc⟩,hn⟩
    have hfL : f∈leafDiskFaces P := by
      by_contra hno
      exact hn ⟨f,Or.inr ⟨hf,hno⟩,hinc⟩
    obtain ⟨g,_,rfl⟩:=hfL
    obtain ⟨a,ha,_⟩:=leaf_incident_edge_exists P g e hinc
    refine ⟨a,?_ ,ha⟩
    intro h
    exact hn (ha ▸ (leaf_edge_retained_iff P S D a).mpr h)
  · rintro ⟨a,ha,rfl⟩
    exact ⟨leaf_edge_old P S D a,fun h=>ha ((leaf_edge_retained_iff P S D a).mp h)⟩

theorem leaf_replacement_edge_count :
    Nat.card ((originalTriComplex K).SupportEdge (leafReplacement P S)) + 3*b.weight =
      Nat.card ((originalTriComplex K).SupportEdge S) := by
  change (leafEdgeSet (leafReplacement P S)).ncard + _=(leafEdgeSet S).ncard
  have hs : leafEdgeSet (leafReplacement P S)⊆leafEdgeSet S := fun e he=>leaf_replacement_old_edges P S D ⟨e,he⟩
  have he := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [leaf_edgeSet_sdiff P S D,leafInternalEdges_card] at he
  omega

theorem leaf_replacement_normal_count :
    Nat.card ((originalTriComplex K).supportComplex (leafReplacement P S)).NormalVertex + b.weight ≤
      Nat.card ((originalTriComplex K).supportComplex S).NormalVertex := by
  have h := (leafGermData P S D).normal_count (originalTriComplex K)
  rwa [leaf_interior_card P] at h

theorem leaf_replacement_face_count (hc : leafCapFace P∉S) :
    (leafReplacement P S).ncard+2*b.weight=S.ncard := by
  rw [leafReplacement,Set.ncard_insert_of_notMem (show leafCapFace P∉S \ leafDiskFaces P from fun h=>hc h.1),Set.ncard_sdiff D.selected,leaf_diskFaces_card]
  have h := Set.ncard_le_ncard D.selected
  rw [leaf_diskFaces_card] at h
  omega

omit [Fintype V] in
theorem leaf_replacement_label_subset :
    (originalTriComplex K).supportLabels (leafReplacement P S)⊆(originalTriComplex K).supportLabels S := by
  intro v hv
  obtain ⟨e,d,he⟩ := ((originalTriComplex K).supportLabels_mem_iff _ _).mp hv
  exact ((originalTriComplex K).supportLabels_mem_iff _ _).mpr
    ⟨⟨e.val,leaf_replacement_old_edges P S D e⟩,d,he⟩

#print axioms leaf_replacement_edge_count
#print axioms leaf_replacement_normal_count
#print axioms leaf_replacement_face_count
end
end RandomThresholds.PlanarEnumeration
