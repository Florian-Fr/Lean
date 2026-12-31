import RandomThresholds.LocalGlobalOutside

/-! The actual marked rim of a disk and its exterior, parametrized by
the common index cycle with exact transported barycentric coordinates. -/

namespace RandomThresholds.LocalGlobal
open Finset Set TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem boundary_exact_rim : D.incidence.boundary D.incidence.faces = Finset.univ.image D.rim := D.boundary_exact

theorem rim_in_boundary (i : Fin (b+3)) : D.rim i ∈ D.incidence.boundary D.incidence.faces := by
  rw [D.boundary_exact_rim]
  exact mem_image_of_mem _ (mem_univ i)

theorem rim_face (i : Fin (b+3)) : D.rim i ∈ D.complex :=
  ((mem_sizeFaces _ _).mp (mem_filter.mp (D.rim_in_boundary i)).1).1

theorem boundary_isEdge (i : Fin (b+3)) : D.complex.IsEdge (D.boundaryVertex i) (D.boundaryVertex (i+1)) :=
  D.complex.isEdge_iff.mpr ⟨D.rim i,D.rim_face i,by simp [rim],by simp [rim]⟩

def rimEmbedding : Fin (b+3) ↪ Fin D.n := ⟨D.boundaryVertex,D.boundary_inj⟩

def rimPre : PreAbstractSimplicialComplex (Fin D.n) :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.map D.rimEmbedding

theorem rimPre_le : D.rimPre ≤ D.complex.toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
  obtain ⟨hne,i,hi⟩ := mem_indexCycleComplex.mp ht
  apply (D.complex.isRelLowerSet_faces (D.rim_face i)).2 _ (hne.image _)
  simpa [indexEdge,rim,rimEmbedding] using image_subset_image hi

theorem rimPre_carrier (x : D.complex.Realization) :
    x.val.support ∈ D.rimPre ↔ x ∈ cycleCarrier D.complex (D.incidence.boundary D.incidence.faces) := by
  rw [D.boundary_exact_rim]
  constructor
  · intro hx
    obtain ⟨t,ht,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hx
    obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp ht
    refine ⟨D.rim i,mem_image_of_mem _ (mem_univ i),?_⟩
    rw [← heq]
    simpa [indexEdge,rim,rimEmbedding] using image_subset_image hi
  · rintro ⟨e,he,hsub⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have heq : D.rim i = (indexEdge i).image D.rimEmbedding := by simp [rim,indexEdge,rimEmbedding]
    rw [heq] at hsub
    obtain ⟨t,ht,hte⟩ := subset_image_iff.mp hsub
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,mem_indexCycleComplex.mpr
      ⟨Finset.image_nonempty.mp (hte ▸ (D.complex.isRelLowerSet_faces (D.complex.support_mem x)).1),i,ht⟩,hte⟩

/-- Exact actual marked rim homeomorphism. -/
def domainRimHomeo : (indexCycleComplex b).Realization ≃ₜ
    ↥(cycleCarrier D.complex (D.incidence.boundary D.incidence.faces)) :=
  ((indexCycleComplex b).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    D.rimEmbedding rfl rfl D.rimPre_le).trans (Homeomorph.setCongr (s:={x : D.complex.Realization | x.val.support ∈ D.rimPre}) (t:=cycleCarrier D.complex (D.incidence.boundary D.incidence.faces)) (Set.ext D.rimPre_carrier))

theorem domainRimHomeo_val (x : (indexCycleComplex b).Realization) :
    (D.domainRimHomeo x).val.val = Finsupp.mapDomain D.rimEmbedding x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ rfl rfl D.rimPre_le x

namespace ActualSubdisk
variable {D} {U : Finset (Finset (Fin D.n))} {c : ℕ} (d : D.ActualSubdisk U c)

theorem rim_image (i : Fin (c+3)) :
    (d.domain.rim i).map d.embedding ∈ D.incidence.boundary U := by
  rw [← d.boundaryLabels]
  exact mem_image_of_mem _ (d.domain.rim_in_boundary i)

theorem outsideRim_active (i : Fin (c+3)) :
    d.embedding (d.domain.boundaryVertex i) ∈ D.activeVertices (D.outsideGenerators U) :=
  mem_biUnion.mpr ⟨(d.domain.rim i).map d.embedding,Finset.mem_union_right _ (d.rim_image i),
    mem_map_of_mem _ (by simp [rim])⟩

def outsideRim (i : Fin (c+3)) : Fin (D.activeVertices (D.outsideGenerators U)).card :=
  (D.relabelEquiv _).symm ⟨d.embedding (d.domain.boundaryVertex i),d.outsideRim_active i⟩

@[simp] theorem outsideRim_label (i : Fin (c+3)) :
    D.relabelVertex (D.outsideGenerators U) (d.outsideRim i) = d.embedding (d.domain.boundaryVertex i) := by
  change ((D.relabelEquiv _) ((D.relabelEquiv _).symm _)).val = _
  rw [Equiv.apply_symm_apply]

theorem outsideRim_injective : Function.Injective d.outsideRim := by
  intro i j h
  apply d.domain.boundary_inj
  apply d.embedding.injective
  rw [← d.outsideRim_label,← d.outsideRim_label,h]

theorem outsideRim_face (i : Fin (c+3)) :
    {d.outsideRim i,d.outsideRim (i+1)} ∈ D.relabeledComplex (D.outsideGenerators U) := by
  apply D.mem_relabeledComplex.mpr
  have he : D.relabelFace (D.outsideGenerators U) {d.outsideRim i,d.outsideRim (i+1)} =
      (d.domain.rim i).map d.embedding := by simp [relabelFace,rim]
  rw [he]
  apply TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators_of_mem
  · exact Finset.mem_union_right _ (d.rim_image i)
  · exact ((D.complex.isRelLowerSet_faces ((mem_sizeFaces _ _).mp (mem_filter.mp (d.rim_image i)).1).1).1)

theorem outsideRim_isEdge (i : Fin (c+3)) :
    (D.relabeledComplex (D.outsideGenerators U)).IsEdge (d.outsideRim i) (d.outsideRim (i+1)) :=
  (D.relabeledComplex _).isEdge_iff.mpr ⟨_,d.outsideRim_face i,by simp,by simp⟩

def exteriorMap (_d : D.ActualSubdisk U c) (a : (D.relabeledComplex (D.outsideGenerators U)).Realization) : D.complex.Realization :=
  (D.genRegionHomeo (D.outsideGenerators_faces U) a).val

def oldSubdiskMap (a : d.domain.complex.Realization) : D.complex.Realization :=
  (d.carrierHomeo a).val

theorem exteriorMap_injective : Function.Injective d.exteriorMap :=
  Subtype.val_injective.comp (D.genRegionHomeo (D.outsideGenerators_faces U)).injective

theorem oldSubdiskMap_injective : Function.Injective d.oldSubdiskMap :=
  Subtype.val_injective.comp d.carrierHomeo.injective

theorem exteriorMap_val (a : (D.relabeledComplex (D.outsideGenerators U)).Realization) :
    (d.exteriorMap a).val = Finsupp.mapDomain (D.relabelVertex _) a.val :=
  D.genRegionHomeo_val (D.outsideGenerators_faces U) a

theorem oldSubdiskMap_val (a : d.domain.complex.Realization) :
    (d.oldSubdiskMap a).val = Finsupp.mapDomain d.embedding a.val := d.carrierCoordinates a

theorem exteriorMap_continuous : Continuous d.exteriorMap :=
  continuous_subtype_val.comp (D.genRegionHomeo (D.outsideGenerators_faces U)).continuous

theorem oldSubdiskMap_continuous : Continuous d.oldSubdiskMap :=
  continuous_subtype_val.comp d.carrierHomeo.continuous

theorem exteriorMap_range : Set.range d.exteriorMap = D.regionCarrier (D.outsideGenerators U) := by
  ext x
  exact ⟨fun ⟨a,ha⟩ => ha ▸ (D.genRegionHomeo (D.outsideGenerators_faces U) a).property,
    fun hx => ⟨(D.genRegionHomeo (D.outsideGenerators_faces U)).symm ⟨x,hx⟩,
      congrArg Subtype.val ((D.genRegionHomeo (D.outsideGenerators_faces U)).apply_symm_apply ⟨x,hx⟩)⟩⟩

theorem oldSubdiskMap_range : Set.range d.oldSubdiskMap = D.regionCarrier U := by
  ext x
  exact ⟨fun ⟨a,ha⟩ => ha ▸ (d.carrierHomeo a).property,
    fun hx => ⟨d.carrierHomeo.symm ⟨x,hx⟩,congrArg Subtype.val (d.carrierHomeo.apply_symm_apply ⟨x,hx⟩)⟩⟩

theorem oldSubdiskMap_onRim (a : d.domain.complex.Realization) :
    d.oldSubdiskMap a ∈ cycleCarrier D.complex (D.incidence.boundary U) ↔
      a ∈ cycleCarrier d.domain.complex (d.domain.incidence.boundary d.domain.incidence.faces) := by
  have hsupp : (d.oldSubdiskMap a).val.support = a.val.support.map d.embedding := by
    rw [d.oldSubdiskMap_val,Finsupp.mapDomain_support_of_injective d.embedding.injective,map_eq_image]
  change (∃ e ∈ D.incidence.boundary U,(d.oldSubdiskMap a).val.support ⊆ e) ↔ _
  rw [hsupp,← d.boundaryLabels]
  constructor
  · rintro ⟨e,he,hsub⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact ⟨f,hf,map_subset_map.mp hsub⟩
  · rintro ⟨f,hf,hsub⟩
    exact ⟨f.map d.embedding,mem_image_of_mem _ hf,map_subset_map.mpr hsub⟩

end ActualSubdisk
end DiskDomain
end
end RandomThresholds.LocalGlobal
