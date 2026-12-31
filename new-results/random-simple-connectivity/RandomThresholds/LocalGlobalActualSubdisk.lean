import RandomThresholds.LocalGlobalRelabeledRegion

/-! Actual relabeled disk domains for the Jordan hulls, with exact area,
perimeter, old simplex labels, and marked boundary sphere. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Set Metric
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- An actual relabeled subdisk of the original domain, including its
realization into the old face carrier and a marked disk-pair chart. -/
structure ActualSubdisk (D : DiskDomain b) (U : Finset (Finset (Fin D.n))) (c : ℕ) where
  domain : DiskDomain c
  embedding : Fin domain.n ↪ Fin D.n
  simplexMap : IsSimplicialVertexMap domain.complex D.complex embedding
  triangleLabels : (sizeFaces domain.complex 3).image (fun t => t.map embedding) = U
  edgeLabels : (sizeFaces domain.complex 2).image (fun t => t.map embedding) = U.biUnion D.incidence.sides
  boundaryLabels : (domain.incidence.boundary domain.incidence.faces).image (fun t => t.map embedding) = D.incidence.boundary U
  carrierHomeo : domain.complex.Realization ≃ₜ ↥(D.regionCarrier U)
  carrierCoordinates : ∀ x, (carrierHomeo x).val.val = Finsupp.mapDomain embedding x.val
  pairHomeo : ∃ h : domain.complex.Realization ≃ₜ ↥(closedBall (0 : ℝ × ℝ) 1),
    ∀ x, x ∈ cycleCarrier domain.complex (domain.incidence.boundary domain.incidence.faces) ↔ ‖(h x : ℝ × ℝ)‖ = 1

namespace ActualSubdisk
variable {D} {U : Finset (Finset (Fin D.n))} {c : ℕ} (d : D.ActualSubdisk U c)

theorem area_eq : d.domain.area = U.card := by
  have h := congrArg Finset.card d.triangleLabels
  rw [card_image_of_injective _ (map_injective d.embedding)] at h
  exact h

theorem perimeter_eq : d.domain.perimeter = D.incidence.perimeter U := by
  have h := congrArg Finset.card d.boundaryLabels
  rw [card_image_of_injective _ (map_injective d.embedding)] at h
  rw [d.domain.perimeter_eq_boundary]
  exact h

end ActualSubdisk

/-- Construct an actual subdisk for a nonempty, dual-connected old face
region whose boundary is minimally even. This includes the region and
its precise marked boundary homeomorphism, with no additional disk
recognition or incidence hypothesis. -/
theorem exists_actualSubdisk {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty) (hconn : D.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U) :
    ∃ c : ℕ, Nonempty (D.ActualSubdisk U c) := by
  classical
  let C := D.incidence.boundary U
  have hC : C ⊆ D.incidence.edges := filter_subset _ _
  have hc : C.Nonempty := by
    by_contra h
    exact hne.ne_empty (D.boundary_empty_implies_empty hU (Finset.not_nonempty_iff_eq_empty.mp h))
  have hcard : ∀ e ∈ C, e.card = 2 := fun e he => ((mem_sizeFaces _ _).mp (hC he)).2
  have hfaces : ∀ f ∈ D.incidence.faces, EvenEdges id (D.incidence.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  obtain ⟨v,p,hp,hEq⟩ := minimal_even_family_is_cycle hc hcard (D.incidence.boundary_even id hfaces hU) hminimal
  obtain ⟨c,word,hinj,hword⟩ := cycle_word p hp hEq
  have hAc (i : Fin (c+3)) : word i ∈ D.activeVertices U := by
    have he : ({word i,word (i+1)}:Finset (Fin D.n)) ∈ C := hword ▸ mem_image_of_mem _ (mem_univ i)
    have hdeg := (mem_filter.mp he).2
    obtain ⟨f,hf⟩ : (U.filter fun f => ({word i,word (i+1)}:Finset (Fin D.n)) ∈ D.incidence.sides f).Nonempty :=
      card_pos.mp (by change 0 < D.incidence.degree U {word i,word (i+1)}; omega)
    exact mem_biUnion.mpr ⟨f,(mem_filter.mp hf).1,(mem_powersetCard.mp (mem_filter.mp hf).2).1 (mem_insert_self _ _)⟩
  let w : Fin (c+3) → Fin (D.activeVertices U).card := fun i => (D.relabelEquiv U).symm ⟨word i,hAc i⟩
  have hw (i : Fin (c+3)) : D.relabelVertex U (w i) = word i := by
    change (D.relabelEquiv U ((D.relabelEquiv U).symm _)).val = _
    simp
  have hwi : Function.Injective w := fun i j h => hinj (by rw [← hw i,← hw j,h])
  have hside (i : Fin (c+3)) : D.relabelFace U {w i,w (i+1)} = {word i,word (i+1)} := by
    simp [relabelFace,hw]
  have hside_inj : Function.Injective (fun i => ({w i,w (i+1)} : Finset (Fin (D.activeVertices U).card))) := by
    intro i j h
    apply cycle_pair_inj
    apply image_injective hwi
    simpa using h
  have hboundary_exact : (D.relabeledIncidence hU).boundary (D.relabeledIncidence hU).faces =
      Finset.univ.image (fun i => ({w i,w (i+1)} : Finset (Fin (D.activeVertices U).card))) := by
    apply image_injective (D.relabelFace_injective U)
    rw [D.relabeled_boundary hU,Finset.image_image]
    simpa only [Function.comp_def,hside] using hword.symm
  obtain ⟨hHomeo,hPair⟩ := D.regionCarrier_disk_homeo hU hne hconn hminimal
  let eHomeo := D.relabeledRealizationHomeo hU
  let chart := eHomeo.trans hHomeo
  let N : DiskDomain c := ⟨(D.activeVertices U).card,D.relabeledComplex U,D.relabeled_dimension_two hU,
    ⟨chart⟩,(fun e he => (D.relabeled_edge_degree_bounds hU e he).2),
    (fun e he => (D.relabeled_edge_degree_bounds hU e he).1),w,hwi,hside_inj,hboundary_exact⟩
  refine ⟨c,⟨⟨N,D.relabelVertex U,?_,D.relabeled_triangles hU,D.relabeled_edges hU,
    D.relabeled_boundary hU,eHomeo,D.relabeledRealizationHomeo_val hU,⟨chart,?_⟩⟩⟩⟩
  · intro s hs
    have he := D.mem_relabeledComplex.mp hs
    refine ⟨D.relabelFace U s,D.regionPre_le hU he,?_⟩
    intro v hv
    exact mem_map_of_mem _ hv
  · intro x
    rw [show ‖(chart x : ℝ × ℝ)‖ = 1 ↔ (eHomeo x).val ∈ cycleCarrier D.complex C from (hPair (eHomeo x)).symm]
    have hsupp : (eHomeo x).val.val.support = D.relabelFace U x.val.support := by
      rw [D.relabeledRealizationHomeo_val hU,Finsupp.mapDomain_support_of_injective (D.relabelVertex U).injective]
      exact (map_eq_image _ _).symm
    change (∃ e ∈ (D.relabeledIncidence hU).boundary (D.relabeledIncidence hU).faces,x.val.support ⊆ e) ↔
      (∃ e ∈ C,(eHomeo x).val.val.support ⊆ e)
    rw [hsupp]
    change (∃ e ∈ (D.relabeledIncidence hU).boundary (D.relabeledIncidence hU).faces,x.val.support ⊆ e) ↔
      (∃ e ∈ D.incidence.boundary U,D.relabelFace U x.val.support ⊆ e)
    rw [← D.relabeled_boundary hU]
    constructor
    · rintro ⟨e,he,hsub⟩
      exact ⟨D.relabelFace U e,mem_image_of_mem _ he,map_subset_map.mpr hsub⟩
    · rintro ⟨e,he,hsub⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact ⟨a,ha,map_subset_map.mp hsub⟩

end DiskDomain
end RandomThresholds.LocalGlobal
