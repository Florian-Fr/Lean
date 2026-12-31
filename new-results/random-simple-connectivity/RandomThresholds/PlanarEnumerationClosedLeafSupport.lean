import RandomThresholds.PlanarEnumerationClosedLeafData
import RandomThresholds.ActualMergerWitness
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)} {b : IrredBlock V} {lab : V→Fin n}
variable (P : CleanLabelledPatchK K b.sphere lab)
local instance closedLeafOriginalE : Fintype (OriginalEdge K) := Fintype.ofFinite _
local instance closedLeafOriginalF : Fintype (OriginalTriangle K) := Fintype.ofFinite _

abbrev QX := originalTriComplex K
variable (S : Set (OriginalTriangle K))
def leafReplacement : Set (OriginalTriangle K) := insert (leafCapFace P) (S\leafDiskFaces P)

/-- Geometric inputs of a genuine closed leaf contraction. Every noncap
face is selected, all patch edges have degree exactly two, and all old
faces outside the leaf avoid its private interior labels. -/
structure ClosedLeafSupport where
  selected : leafDiskFaces P⊆S
  regular : ∀ e : PatchE b.sphere,
    ({f∈S | (originalTriComplex K).incident (P.labels.edge e) f}:Set (OriginalTriangle K)).ncard=2
  privateInterior : ∀ f∈S,f∉leafDiskFaces P→
    Disjoint (↑(originalTriangleTest K f):Set (Fin n)) (leafInterior (b:=b) (lab:=lab))

variable (D : ClosedLeafSupport P S)
include D

omit [Fintype V] in
theorem leaf_edge_old (e : PatchE b.sphere) :
    ∃ f∈S,(originalTriComplex K).incident (P.labels.edge e) f := by
  obtain ⟨f,hf,hfc,hfn,hsub⟩:=noncap_triangle_over_edge b e.property.1 e.property.2
  let f' : PatchF b.sphere := ⟨f,hf,hfc⟩
  exact ⟨P.labels.face f',D.selected ⟨f',fun h=>hfn (congrArg Subtype.val h),rfl⟩,
    (leaf_edge_incident_iff P e f').mpr hsub⟩

omit [Fintype V] in
theorem leaf_edge_retained_iff (e : PatchE b.sphere) :
    (∃ f∈leafReplacement P S,(originalTriComplex K).incident (P.labels.edge e) f) ↔
      e.val⊆b.root := by
  constructor
  · rintro ⟨f,hf,hinc⟩
    rcases hf with rfl|hf
    · exact (leaf_edge_incident_iff P _ _).mp hinc
    · by_contra hn
      obtain ⟨v,hve,hvr⟩:=not_subset.mp hn
      have hv := mem_vertices_of_mem e.property.1 hve
      have hs := (original_incident_subset K _ _).mp hinc
      rw [P.edge_exact] at hs
      exact Set.disjoint_left.mp (D.privateInterior f hf.1 hf.2)
        (hs (mem_image_of_mem _ hve)) ⟨v,⟨hv,hvr⟩,rfl⟩
  · intro he
    exact ⟨leafCapFace P,Or.inl rfl,(leaf_edge_incident_iff P _ _).mpr he⟩

omit [Fintype V] in
theorem leaf_replacement_old_edges (e : (originalTriComplex K).SupportEdge (leafReplacement P S)) :
    ∃ f∈S,(originalTriComplex K).incident e.val f := by
  obtain ⟨f,hf,hinc⟩:=e.property
  rcases hf with rfl|hf
  · obtain ⟨g,hg,_⟩:=leaf_incident_edge_exists P (leafCap (b:=b)) e.val hinc
    rw [←hg]
    exact leaf_edge_old P S D g
  · exact ⟨f,hf.1,hinc⟩

omit [Fintype V] in
theorem leaf_replacement_no_interior (e : (originalTriComplex K).SupportEdge (leafReplacement P S)) (d : Bool) :
    (originalTriComplex K).endpoint e.val d∉leafInterior (b:=b) (lab:=lab) := by
  obtain ⟨f,hf,hinc⟩:=e.property
  have hv := (original_incident_subset K _ _).mp hinc (leaf_endpoint_mem e.val d)
  rcases hf with rfl|hf
  · exact Set.disjoint_left.mp (leaf_cap_avoids_interior P) hv
  · exact Set.disjoint_left.mp (D.privateInterior f hf.1 hf.2) hv

omit [Fintype V] in
theorem leaf_interior_old (v : Fin n) (hv : v∈leafInterior (b:=b) (lab:=lab)) :
    ∃ e : (originalTriComplex K).SupportEdge S,∃ d,(originalTriComplex K).endpoint e.val d=v := by
  obtain ⟨u,⟨hu,hn⟩,rfl⟩:=hv
  have hvertex : ({u}:Finset V)∈b.sphere := hu
  obtain ⟨f,hf,hsub,hfc⟩:=b.sphere_isSphere.isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hvertex
  have huf := hsub (mem_singleton_self u)
  obtain ⟨w,hw⟩:=card_pos.mp (show 0<(f.erase u).card from by rw [card_erase_of_mem huf,hfc];decide)
  have hwf := (mem_erase.mp hw).2
  let e : PatchE b.sphere := ⟨{u,w},(b.sphere.isRelLowerSet_faces hf).2
    (insert_subset_iff.mpr ⟨huf,singleton_subset_iff.mpr hwf⟩) (by simp),card_pair (mem_erase.mp hw).1.symm⟩
  have hmem : lab u∈originalEdgeSet K (P.labels.edge e) := by rw [P.edge_exact];exact mem_image_of_mem _ (by simp [e])
  obtain ⟨d,hd⟩:=(leaf_endpoint_iff _ _).mp hmem
  exact ⟨⟨_,leaf_edge_old P S D e⟩,d,hd⟩

omit D [Fintype V] in
theorem leaf_cap_corner (v : Fin n) (hv : v∈originalTriangleTest K (leafCapFace P)) :
    ∃ d : Dart ((originalTriComplex K).SupportEdge (leafReplacement P S)),
      ((originalTriComplex K).supportComplex (leafReplacement P S)).incident d.1 ⟨leafCapFace P,Or.inl rfl⟩ ∧
      (originalTriComplex K).endpoint d.1.val d.2=v := by
  obtain ⟨w,hw⟩:=card_pos.mp (show 0<((originalTriangleTest K (leafCapFace P)).erase v).card from by
    rw [card_erase_of_mem hv,originalTriangleTest_card];decide)
  have hpair : ({v,w}:Finset (Fin n))⊆originalTriangleTest K (leafCapFace P) :=
    insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr (mem_erase.mp hw).2⟩
  obtain ⟨e,he⟩:=originalEdgeSet_exists K {v,w} (card_pair (mem_erase.mp hw).1.symm)
    ((K.isRelLowerSet_faces (originalTriangleTest_mem K (leafCapFace P))).2 hpair (by simp))
  have hin : (originalTriComplex K).incident e (leafCapFace P) := (original_incident_subset K _ _).mpr (he.symm ▸ hpair)
  have hc : leafCapFace P∈leafReplacement P S := Or.inl rfl
  let e' : (originalTriComplex K).SupportEdge (leafReplacement P S) := ⟨e,leafCapFace P,hc,hin⟩
  have hm : v∈originalEdgeSet K e := he.symm ▸ (by simp)
  obtain ⟨d,hd⟩:=(leaf_endpoint_iff _ _).mp hm
  obtain ⟨i,hi⟩:=hin
  exact ⟨(e',d),⟨i,Subtype.ext hi⟩,hd⟩

omit [Fintype V] in
theorem leafGermData : (originalTriComplex K).CapGermData S (leafReplacement P S)
    (leafCapFace P) (leafDiskFaces P) (leafInterior (b:=b) (lab:=lab)) where
  cap_mem := Or.inl rfl
  old_of_new := leaf_replacement_old_edges P S D
  retained_away := fun f hf hn=>Or.inr ⟨hf,hn⟩
  no_interior_new := leaf_replacement_no_interior P S D
  interior_old := leaf_interior_old P S D
  dropped_corner := by
    intro e d hn hI
    obtain ⟨f,hf,hinc⟩:=e.property
    have hfL : f∈leafDiskFaces P := by
      by_contra hno;exact hn ⟨f,Or.inr ⟨hf,hno⟩,hinc⟩
    obtain ⟨g,_,rfl⟩:=hfL
    obtain ⟨a,ha,_⟩:=leaf_incident_edge_exists P g e.val hinc
    have hv := leaf_endpoint_mem e.val d
    rw [←ha,P.edge_exact] at hv
    obtain ⟨v,hve,he⟩:=mem_image.mp hv
    rw [ha] at he
    have hvr : v∈b.root := by
      by_contra hno
      exact hI ⟨v,⟨mem_vertices_of_mem a.property.1 hve,hno⟩,he⟩
    apply leaf_cap_corner P S
    rw [leafCapFace,P.face_exact]
    exact mem_image.mpr ⟨v,hvr,he⟩
  patch_retained_cap := by
    rintro f hf ⟨g,_,rfl⟩ e he
    obtain ⟨a,ha,_⟩:=leaf_incident_edge_exists P g e.val he
    have hb : a.val⊆b.root := (leaf_edge_retained_iff P S D a).mp (ha.symm ▸ e.property)
    rw [←ha]
    exact (leaf_edge_incident_iff P a (leafCap (b:=b))).mpr hb

#print axioms leafGermData
end
end RandomThresholds.PlanarEnumeration
