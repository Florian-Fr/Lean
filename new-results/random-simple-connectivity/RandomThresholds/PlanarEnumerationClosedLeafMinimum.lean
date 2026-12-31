import RandomThresholds.ActualMergerTestBudget
import RandomThresholds.PlanarEnumerationClosedLeafConnectivity
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)} {b : IrredBlock V} {lab : V→Fin n}
variable (P : CleanLabelledPatchK K b.sphere lab) (S : Set (OriginalTriangle K)) (D : ClosedLeafSupport P S)
local instance closedMinE : Fintype (OriginalEdge K) := Fintype.ofFinite _
local instance closedMinF : Fintype (OriginalTriangle K) := Fintype.ofFinite _
local instance closedMinSubF (T : Set (OriginalTriangle K)) : Fintype T := Fintype.ofFinite _
local instance closedMinSubE (T : Set (OriginalTriangle K)) :
    Fintype ((originalTriComplex K).SupportEdge T) := Fintype.ofFinite _
include D

theorem leaf_cap_present_all (hc : leafCapFace P∈S)
    (hconn : ((originalTriComplex K).supportComplex S).DualConnected) :
    S=leafAllFaces P := by
  have hsub : leafAllFaces P⊆S := by
    rw [leaf_all_eq]
    rintro f (rfl|hf)
    · exact hc
    · exact D.selected hf
  have hAdj {f g : S} (hf : f.val∈leafAllFaces P) (ha : ((originalTriComplex K).supportComplex S).FaceAdj f g) :
      g.val∈leafAllFaces P := by
    obtain ⟨f',he⟩:=hf
    obtain ⟨e,hif,hig⟩:=ha
    obtain ⟨i,hi⟩:=hif
    have h : (originalTriComplex K).incident e.val (P.labels.face f') :=
      ⟨i,he.symm ▸ congrArg Subtype.val hi⟩
    obtain ⟨a,ha,_⟩:=leaf_incident_edge_exists P f' e.val h
    obtain ⟨u,v,huv,huvSet⟩:=all_sphere_edges b.sphere_isSphere a.property.1 a.property.2
    have hu : u∈b.sphere.incidentFacets 2 a.val := huvSet.symm ▸ (by simp)
    have hv : v∈b.sphere.incidentFacets 2 a.val := huvSet.symm ▸ (by simp)
    obtain ⟨huS,huA,huC⟩:=mem_incidentFacets_iff.mp hu
    obtain ⟨hvS,hvA,hvC⟩:=mem_incidentFacets_iff.mp hv
    let u' : PatchF b.sphere := ⟨u,huS,huC⟩
    let v' : PatchF b.sphere := ⟨v,hvS,hvC⟩
    have H := leaf_regular_pair P S D a (hsub ⟨u',rfl⟩) (hsub ⟨v',rfl⟩)
      ((leaf_edge_incident_iff P a u').mpr huA) ((leaf_edge_incident_iff P a v').mpr hvA)
      (P.face_inj.ne (fun h=>huv (congrArg Subtype.val h)))
    obtain ⟨j,hj⟩:=hig
    have hg : g.val∈{t∈S | (originalTriComplex K).incident (P.labels.edge a) t} :=
      ⟨g.property,j,ha.symm ▸ congrArg Subtype.val hj⟩
    rw [H] at hg
    rcases hg with h|h
    · exact ⟨u',h.symm⟩
    · exact ⟨v',(Set.mem_singleton_iff.mp h).symm⟩
  refine Set.Subset.antisymm ?_ hsub
  intro f hf
  have h := hconn.2 ⟨leafCapFace P,hc⟩ ⟨f,hf⟩
  have hm : ∀ g : S,Relation.EqvGen ((originalTriComplex K).supportComplex S).FaceAdj ⟨leafCapFace P,hc⟩ g → g.val∈leafAllFaces P := by
    -- Propagate the symmetric equivalence relation by proving invariance.
    have H : ∀ a b' : S,Relation.EqvGen ((originalTriComplex K).supportComplex S).FaceAdj a b' →
        (a.val∈leafAllFaces P ↔ b'.val∈leafAllFaces P) := by
      intro a g hh
      induction hh with
      | rel f g h =>
        refine ⟨fun hf=>hAdj hf h,fun hg=>hAdj hg ?_⟩
        obtain ⟨e,he1,he2⟩:=h
        exact ⟨e,he2,he1⟩
      | refl=>rfl
      | symm _ _ _ ih=>exact ih.symm
      | trans _ _ _ _ _ ih ih'=>exact ih.trans ih'
    intro g hg
    exact (H _ _ hg).mp ⟨leafCap (b:=b),rfl⟩
  exact hm _ h

theorem leaf_all_edges (hc : S=leafAllFaces P) :
    leafEdgeSet S=Set.range P.labels.edge := by
  ext e
  constructor
  · rintro ⟨f,hf,hinc⟩
    rw [hc] at hf
    obtain ⟨g,rfl⟩:=hf
    obtain ⟨a,ha,_⟩:=leaf_incident_edge_exists P g e hinc
    exact ⟨a,ha⟩
  · rintro ⟨a,rfl⟩
    exact leaf_edge_old P S D a

theorem leaf_cap_present_not_dense (hc : leafCapFace P∈S)
    (hconn : ((originalTriComplex K).supportComplex S).DualConnected) :
    (Nat.card ((originalTriComplex K).SupportEdge S):ℤ)≤
      3*((Nat.card ((originalTriComplex K).supportComplex S).NormalVertex:ℤ)-1) := by
  have hS := leaf_cap_present_all P S D hc hconn
  have hE : Nat.card ((originalTriComplex K).SupportEdge S)=3*(b.weight+1) := by
    change (leafEdgeSet S).ncard=_
    rw [leaf_all_edges P S D hS,Set.ncard_range_of_injective P.edge_inj,leaf_patch_edge_card]
  have hlabel : (lab '' b.sphere.vertices)⊆↑((originalTriComplex K).supportLabels S) := by
    rintro v ⟨u,hu,rfl⟩
    have hvertex : ({u}:Finset V)∈b.sphere := hu
    obtain ⟨f,hf,hsub,hfc⟩:=b.sphere_isSphere.isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hvertex
    have huf := hsub (mem_singleton_self u)
    obtain ⟨w,hw⟩:=card_pos.mp (show 0<(f.erase u).card from by rw [card_erase_of_mem huf,hfc];decide)
    let e : PatchE b.sphere := ⟨{u,w},(b.sphere.isRelLowerSet_faces hf).2
      (insert_subset_iff.mpr ⟨huf,singleton_subset_iff.mpr (mem_erase.mp hw).2⟩) (by simp),
      card_pair (mem_erase.mp hw).1.symm⟩
    have hm : lab u∈originalEdgeSet K (P.labels.edge e) := by rw [P.edge_exact]; exact mem_image_of_mem _ (by simp [e])
    obtain ⟨d,hd⟩:=(leaf_endpoint_iff _ _).mp hm
    exact ((originalTriComplex K).supportLabels_mem_iff _ _).mpr ⟨⟨_,leaf_edge_old P S D e⟩,d,hd⟩
  have hlabelCount := Set.ncard_le_ncard hlabel
  rw [Set.InjOn.ncard_image (leaf_label_inj P),Set.ncard_coe_finset] at hlabelCount
  have hnorm := (originalTriComplex K).supportLabels_le_normalized S
  have hv := block_vertices_ge_four b
  unfold IrredBlock.weight at hE
  omega

/-- A clean terminal disk in a genuinely minimum closed strict dense
support is impossible. All degree, support, connectivity, face/edge and
normalized vertex bounds are actual original-cell calculations. -/
theorem minimum_closed_leaf_impossible (M : ℕ)
    (hS : (originalTriComplex K).IsFlagMergerSupport M S)
    (hmin : ∀ S', (originalTriComplex K).IsFlagMergerSupport M S'→S.ncard≤S'.ncard) :
    False := by
  by_cases hc : leafCapFace P∈S
  · have h := leaf_cap_present_not_dense P S D hc hS.2.1
    exact (not_lt_of_ge h) hS.2.2.2.2
  · let Q := leafReplacement P S
    have hE := leaf_replacement_edge_count P S D
    have hV := leaf_replacement_normal_count P S D
    have hF := leaf_replacement_face_count P S D hc
    change Nat.card ((originalTriComplex K).SupportEdge Q)+3*b.weight=Nat.card ((originalTriComplex K).SupportEdge S) at hE
    change Nat.card ((originalTriComplex K).supportComplex Q).NormalVertex+b.weight≤Nat.card ((originalTriComplex K).supportComplex S).NormalVertex at hV
    change Q.ncard+2*b.weight=S.ncard at hF
    have hχ := hS.2.2.2.1
    have hden := hS.2.2.2.2
    have hχ' : ((originalTriComplex K).supportComplex Q).normalizedChi≤2 := by
      unfold normalizedChi at hχ ⊢
      rw [Nat.card_coe_set_eq] at hχ ⊢
      change Nat.card ((originalTriComplex K).supportComplex S).NormalVertex - (Nat.card ((originalTriComplex K).SupportEdge S):ℤ) + (S.ncard:ℤ)≤2 at hχ
      omega
    have hstrict : (Nat.card ((originalTriComplex K).SupportEdge Q):ℤ)>3*((Nat.card ((originalTriComplex K).supportComplex Q).NormalVertex:ℤ)-1) := by omega
    have hQ : (originalTriComplex K).IsFlagMergerSupport M Q :=
      ⟨(card_le_card (leaf_replacement_label_subset P S D)).trans hS.1,
      leaf_replacement_dual P S D hS.2.1,leaf_replacement_two_faces P S D hc hS.2.2.1,
      hχ',hstrict⟩
    have hm := hmin Q hQ
    have hw : 0<b.weight := by
      unfold IrredBlock.weight
      have := block_vertices_ge_four b
      omega
    omega

#print axioms leaf_cap_present_not_dense
#print axioms minimum_closed_leaf_impossible
end
end RandomThresholds.PlanarEnumeration
