import RandomThresholds.PlanarEnumerationGenericCleanPatch
import RandomThresholds.PlanarEnumerationLMInterior
import RandomThresholds.PlanarEnumerationClosedLeafNormal
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)} {b : IrredBlock V} {lab : V→Fin n}
variable (P : CleanLabelledPatchK K b.sphere lab)

def leafCap : PatchF b.sphere := ⟨b.root,b.root_mem,b.root_card⟩
def leafInterior : Set (Fin n) := lab '' (b.sphere.vertices \ ↑b.root)
def leafDiskFaces : Set (OriginalTriangle K) :=
  P.labels.face '' {f : PatchF b.sphere | f≠leafCap (b:=b)}
def leafAllFaces : Set (OriginalTriangle K) := Set.range P.labels.face
def leafCapFace : OriginalTriangle K := P.labels.face (leafCap (b:=b))

include P in
omit [Fintype V] in
theorem leaf_label_inj : Set.InjOn lab b.sphere.vertices := by
  intro u hu v hv h
  have H : P.labels.vertex ⟨u,hu⟩=P.labels.vertex ⟨v,hv⟩ := by rw [P.vertex_exact,P.vertex_exact];exact h
  exact congrArg Subtype.val (P.vertex_inj H)

omit [Fintype V] in
theorem leaf_edge_incident_iff (e : PatchE b.sphere) (f : PatchF b.sphere) :
    (originalTriComplex K).incident (P.labels.edge e) (P.labels.face f) ↔ e.val⊆f.val := by
  rw [original_incident_subset,P.edge_exact,P.face_exact]
  constructor
  · intro h v hv
    obtain ⟨u,hu,he⟩:=mem_image.mp (h (mem_image_of_mem _ hv))
    have he' := leaf_label_inj P (mem_vertices_of_mem f.property.1 hu) (mem_vertices_of_mem e.property.1 hv) he
    exact he' ▸ hu
  · exact image_subset_image

omit [Fintype V] in
theorem leaf_incident_edge_exists (f : PatchF b.sphere) (e : OriginalEdge K)
    (h : (originalTriComplex K).incident e (P.labels.face f)) :
    ∃ g : PatchE b.sphere,P.labels.edge g=e ∧ g.val⊆f.val := by
  have hh := (original_incident_subset K e _).mp h
  rw [P.face_exact] at hh
  have hS : ∀ a∈originalEdgeSet K e,∃ v∈f.val,lab v=a := by
    intro a ha
    exact mem_image.mp (hh ha)
  let g := f.val.filter (fun v=>lab v∈originalEdgeSet K e)
  have hg : g.image lab=originalEdgeSet K e := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩:=mem_image.mp ha
      exact (mem_filter.mp hv).2
    · intro ha
      obtain ⟨v,hv,he⟩:=hS a ha
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,he.symm ▸ ha⟩,he⟩
  have hc : g.card=2 := by
    rw [← card_image_of_injOn (f:=lab) (s:=g)
      (fun u hu v hv=>leaf_label_inj P (mem_vertices_of_mem f.property.1 ((mem_filter.mp hu).1))
        (mem_vertices_of_mem f.property.1 ((mem_filter.mp hv).1))),hg,originalEdgeSet_card]
  let g' : PatchE b.sphere := ⟨g,(b.sphere.isRelLowerSet_faces f.property.1).2 (filter_subset _ _) (card_pos.mp (by omega)),hc⟩
  exact ⟨g',originalEdgeSet_inj K (by rw [P.edge_exact];exact hg),filter_subset _ _⟩

theorem leaf_endpoint_mem (e : OriginalEdge K) (d : Bool) :
    (originalTriComplex K).endpoint e d∈originalEdgeSet K e := by
  cases d <;> simp [originalTriComplex,originalEndpoint,originalEdgeSet]

theorem leaf_endpoint_iff (e : OriginalEdge K) (v : Fin n) :
    v∈originalEdgeSet K e ↔ ∃ d,(originalTriComplex K).endpoint e d=v := by
  constructor
  · intro h
    rcases mem_insert.mp h with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,(mem_singleton.mp h).symm⟩
  · rintro ⟨d,rfl⟩
    exact leaf_endpoint_mem e d

include P in
theorem leaf_interior_card : (leafInterior (b:=b) (lab:=lab)).ncard=b.weight := by
  unfold leafInterior IrredBlock.weight
  rw [Set.InjOn.ncard_image (show Set.InjOn lab (b.sphere.vertices \ ↑b.root) from fun u hu v hv=>leaf_label_inj P hu.1 hv.1),Set.ncard_sdiff]
  · rw [Set.ncard_coe_finset,b.root_card]
  · exact fun v hv=>mem_vertices_of_mem b.root_mem hv

theorem leaf_diskFaces_card : (leafDiskFaces P).ncard=2*b.weight+1 := by
  rw [leafDiskFaces,Set.ncard_image_of_injective _ P.face_inj]
  have he : {f : PatchF b.sphere | f≠leafCap (b:=b)}=({leafCap (b:=b)}:Set (PatchF b.sphere))ᶜ := by rfl
  rw [he,Set.ncard_compl,Set.ncard_singleton]
  have hcard : Nat.card (PatchF b.sphere)=b.sphere.faceCount 2 := by
    change ({f : Finset V | f∈b.sphere ∧ f.card=3}:Set (Finset V)).ncard=_
    exact block_triangle_ncard b
  rw [hcard,block_faceCount_two]
  have hv := block_vertices_ge_four b
  unfold IrredBlock.weight
  omega

omit [Fintype V] in
theorem leaf_cap_not_disk : leafCapFace P∉leafDiskFaces P := by
  rintro ⟨f,hf,he⟩
  exact hf (P.face_inj he)

omit [Fintype V] in
theorem leaf_all_eq : leafAllFaces P=insert (leafCapFace P) (leafDiskFaces P) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    by_cases hg : g=leafCap (b:=b)
    · exact Or.inl (congrArg P.labels.face hg)
    · exact Or.inr ⟨g,hg,rfl⟩
  · rintro (rfl|⟨g,_,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

omit [Fintype V] in
theorem leaf_face_interior (f : PatchF b.sphere) (hf : f≠leafCap (b:=b)) :
    ∃ v∈leafInterior (b:=b) (lab:=lab),v∈originalTriangleTest K (P.labels.face f) := by
  obtain ⟨u,hu,hur⟩:=noncap_has_interior b.root_card f.property.2 (fun h=>hf (Subtype.ext h))
  exact ⟨lab u,⟨u,⟨mem_vertices_of_mem f.property.1 hu,hur⟩,rfl⟩,by rw [P.face_exact];exact mem_image_of_mem _ hu⟩

omit [Fintype V] in
theorem leaf_cap_avoids_interior : Disjoint (↑(originalTriangleTest K (leafCapFace P)):Set (Fin n))
    (leafInterior (b:=b) (lab:=lab)) := by
  apply Set.disjoint_left.mpr
  intro a ha
  rintro ⟨v,⟨hv,hn⟩,rfl⟩
  rw [leafCapFace,P.face_exact] at ha
  obtain ⟨u,hu,he⟩:=mem_image.mp ha
  have he' := leaf_label_inj P (mem_vertices_of_mem b.root_mem hu) hv he
  exact hn (he' ▸ hu)

#print axioms leaf_diskFaces_card
#print axioms leaf_incident_edge_exists
end
end RandomThresholds.PlanarEnumeration
