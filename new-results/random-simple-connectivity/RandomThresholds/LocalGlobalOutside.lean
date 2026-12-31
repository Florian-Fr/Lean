import RandomThresholds.LocalGlobalActualHull
import RandomThresholds.LocalGlobalThreePiece

/-! The exterior used in a replacement consists of the outside
triangles and the old rim, even if the latter includes edges on the
original disk boundary. Its exact intersection with the old Jordan
subdisk is the actual old cycle carrier. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Set Metric AbstractSimplicialComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

def outsideGenerators (U : Finset (Finset (Fin D.n))) : Finset (Finset (Fin D.n)) :=
  (D.incidence.faces \ U) ∪ D.incidence.boundary U

theorem outsideGenerators_faces (U : Finset (Finset (Fin D.n))) :
    ∀ f ∈ D.outsideGenerators U, f ∈ D.complex := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf|hf
  · exact ((mem_sizeFaces _ _).mp (mem_sdiff.mp hf).1).1
  · exact ((mem_sizeFaces _ _).mp (mem_filter.mp hf).1).1

theorem outsideGenerators_card_le (U : Finset (Finset (Fin D.n))) :
    ∀ f ∈ D.outsideGenerators U, f.card ≤ 3 :=
  fun f hf => D.dimension_two f (D.outsideGenerators_faces U f hf)

theorem outsideGenerators_card_three (U : Finset (Finset (Fin D.n))) :
    (D.outsideGenerators U).filter (fun f => f.card=3) = D.incidence.faces \ U := by
  ext f
  rw [mem_filter,outsideGenerators,Finset.mem_union]
  constructor
  · rintro ⟨hf,hcard⟩
    rcases hf with hf|hf
    · exact hf
    · have hc := ((mem_sizeFaces _ _).mp (mem_filter.mp hf).1).2
      omega
  · intro hf
    exact ⟨Or.inl hf,((mem_sizeFaces _ _).mp (mem_sdiff.mp hf).1).2⟩

theorem regionPre_le_of_faces {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f ∈ D.complex) :
    D.regionPre U ≤ D.complex.toPreAbstractSimplicialComplex := by
  apply TauCeti.PreAbstractSimplicialComplex.ofGenerators_le_iff.mpr
  intro f hf _
  exact hU f hf

def genRegionHomeo {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f ∈ D.complex) :
    (D.relabeledComplex U).Realization ≃ₜ ↥(D.regionCarrier U) :=
  ((D.relabeledComplex U).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (D.relabelVertex U) (D.relabel_map_eq U) rfl (D.regionPre_le_of_faces hU)).trans
      (Homeomorph.setCongr (D.regionCarrier_eq_pre U).symm)

theorem genRegionHomeo_val {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f ∈ D.complex)
    (x : (D.relabeledComplex U).Realization) : ((D.genRegionHomeo hU) x).val.val =
      Finsupp.mapDomain (D.relabelVertex U) x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ (D.relabel_map_eq U) rfl (D.regionPre_le_of_faces hU) x

theorem genRegion_triangles {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f ∈ D.complex) :
    (sizeFaces (D.relabeledComplex U) 3).image (D.relabelFace U) = U.filter (fun f => f.card=3) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hcard⟩ := (mem_sizeFaces _ _).mp hs
    obtain ⟨_,f,hf,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hs)
    have hc : (D.relabelFace U s).card = 3 := by rw [relabelFace,card_map,hcard]
    have hEq := eq_of_subset_of_card_le hsub (by rw [hc]; exact D.dimension_two f (hU f hf))
    exact mem_filter.mpr ⟨hEq.symm ▸ hf,hc⟩
  · intro ht
    obtain ⟨ht,hcard⟩ := mem_filter.mp ht
    have hactive : t ⊆ D.activeVertices U := fun v hv => mem_biUnion.mpr ⟨t,ht,hv⟩
    obtain ⟨s,heq⟩ := D.relabelFace_surj_on_active hactive
    refine mem_image.mpr ⟨s,(mem_sizeFaces _ _).mpr ⟨D.mem_relabeledComplex.mpr ?_,?_⟩,heq⟩
    · rw [heq]
      exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators_of_mem ht ((D.complex.isRelLowerSet_faces (hU t ht)).1)
    · rw [← card_map (D.relabelVertex U),← relabelFace,heq,hcard]

theorem genRegion_dimension_two {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f ∈ D.complex) :
    ∀ s ∈ D.relabeledComplex U, s.card ≤ 3 := by
  intro s hs
  obtain ⟨_,f,hf,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hs)
  have hle := Finset.card_le_card hsub
  rw [relabelFace,card_map] at hle
  exact hle.trans (D.dimension_two f (hU f hf))

theorem outside_cover (U : Finset (Finset (Fin D.n))) (x : D.complex.Realization) :
    x ∈ D.regionCarrier (D.outsideGenerators U) ∨ x ∈ D.regionCarrier U := by
  have hx : x ∈ D.regionCarrier D.incidence.faces := by rw [D.disk_regionCarrier_univ]; trivial
  obtain ⟨f,hf,hsub⟩ := hx
  by_cases h : f∈U
  · exact Or.inr ⟨f,h,hsub⟩
  · exact Or.inl ⟨f,Finset.mem_union_left _ (mem_sdiff.mpr ⟨hf,h⟩),hsub⟩

/-- The two actual old carriers meet precisely in the cycle carrier,
proved from the checked Jordan hull equality and triangular paths. -/
theorem outside_inter_hull {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty) (hconn : D.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U)
    (x : D.complex.Realization) :
    x ∈ D.regionCarrier (D.outsideGenerators U) ∧ x ∈ D.regionCarrier U ↔
      x ∈ cycleCarrier D.complex (D.incidence.boundary U) := by
  constructor
  · rintro ⟨⟨f,hf,hsub⟩,hx⟩
    rcases Finset.mem_union.mp hf with hf|hf
    · by_contra hxb
      obtain ⟨e,heC,_,heH⟩ := (D.planeBoundary_isJordan hU hne hminimal).exists_homeomorph_image_sphere
      have hEq := D.planar_hull_eq_filledHull hU hne hconn hminimal
      have hx' : D.planeEmbedding x ∈ e '' closedBall 0 1 := by
        rw [heH,← hEq]
        exact Set.mem_image_of_mem _ hx
      obtain ⟨z,hz,hez⟩ := hx'
      have hzn := mem_closedBall_zero_iff.mp hz
      have hzl : ‖z‖<1 := lt_of_le_of_ne hzn (fun h => hxb (by
        have hc : D.planeEmbedding x ∈ D.planeBoundary U := by
          rw [← heC,← hez]
          exact Set.mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h)
        obtain ⟨a,ha,hea⟩ := hc
        exact D.planeEmbedding_embedding.injective hea ▸ ha))
      let F : TauCeti.SetLike.Face D.complex := ⟨f,((mem_sizeFaces _ _).mp (mem_sdiff.mp hf).1).1⟩
      have hF := (D.face_side_constant U e heC F ((mem_sizeFaces _ _).mp (mem_sdiff.mp hf).1).2
        x hsub hxb).mp (by rw [← hez,e.symm_apply_apply]; exact hzl)
      have hF' : D.planeEmbedding (baryPoint D.complex F) ∈ D.planeRegion U := by
        rw [hEq,← heH]
        exact ⟨e.symm (D.planeEmbedding (baryPoint D.complex F)),mem_closedBall_zero_iff.mpr hF.le,e.apply_symm_apply _⟩
      obtain ⟨q,⟨g,hg,hsg⟩,heq⟩ := hF'
      have he := D.planeEmbedding_embedding.injective heq
      rw [he,baryPoint_support] at hsg
      have hfg : f=g := eq_of_subset_of_card_le hsg (by rw [((mem_sizeFaces _ _).mp (mem_sdiff.mp hf).1).2,
        ((mem_sizeFaces _ _).mp (hU hg)).2])
      exact (mem_sdiff.mp hf).2 (hfg.symm ▸ hg)
    · exact ⟨f,hf,hsub⟩
  · intro hx
    obtain ⟨e,he,hsub⟩ := hx
    exact ⟨⟨e,Finset.mem_union_right _ he,hsub⟩,D.boundaryCarrier_subset ⟨e,he,hsub⟩⟩

/-- All original outer boundary edges are retained in the exterior
generators: either their unique triangle is outside or the edge is
on the replaced disk's rim. -/
theorem outer_edge_in_exterior {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    {e : Finset (Fin D.n)} (he : e ∈ D.incidence.boundary D.incidence.faces) :
    e ∈ D.regionPre (D.outsideGenerators U) := by
  obtain ⟨heE,hdeg⟩ := mem_filter.mp he
  have hpos : 0 < (D.incidence.faces.filter fun f => e ∈ D.incidence.sides f).card := by
    change D.incidence.degree D.incidence.faces e = 1 at hdeg
    change 0 < D.incidence.degree D.incidence.faces e
    omega
  obtain ⟨f,hf⟩ := card_pos.mp hpos
  obtain ⟨hfF,hfe⟩ := mem_filter.mp hf
  have hsub := (mem_powersetCard.mp hfe).1
  have hne : e.Nonempty := card_pos.mp (by rw [((mem_sizeFaces _ _).mp heE).2]; decide)
  by_cases h : f∈U
  · have hdegU : D.incidence.degree U e = 1 := by
      have hle : D.incidence.degree U e ≤ D.incidence.degree D.incidence.faces e :=
        card_le_card (filter_subset_filter _ hU)
      have hp : 0 < D.incidence.degree U e := card_pos.mpr ⟨f,mem_filter.mpr ⟨h,hfe⟩⟩
      omega
    have hmem : e ∈ D.incidence.boundary U := mem_filter.mpr ⟨heE,hdegU⟩
    exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mpr ⟨hne,e,Finset.mem_union_right _ hmem,Finset.Subset.rfl⟩
  · exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mpr
      ⟨hne,f,Finset.mem_union_left _ (mem_sdiff.mpr ⟨hfF,h⟩),hsub⟩

end DiskDomain
end
end RandomThresholds.LocalGlobal
