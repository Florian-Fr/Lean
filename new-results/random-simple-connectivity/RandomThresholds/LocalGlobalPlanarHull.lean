import RandomThresholds.LocalGlobalRegionRealization

/-! Planar topology of a cycle-bounded hull. Its actual embedded carrier
is closed, its boundary is a Jordan curve, and intrinsic H1 vanishing
forces containment of the whole Jordan disk. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Set Metric
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem planeEmbedding_closedEmbedding : Topology.IsClosedEmbedding D.planeEmbedding :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.comp
    ((Topology.IsClosedEmbedding.subtypeVal isClosed_closedBall).comp (Classical.choice D.diskHomeo).isClosedEmbedding)

/-- The closed face carrier consists precisely of points whose support
is contained in that face. -/
theorem supportSubset_closed (s : Finset (Fin D.n)) :
    IsClosed {x : D.complex.Realization | x.val.support ⊆ s} := by
  classical
  let f := fun v : Fin D.n => {x : D.complex.Realization | x.val v = 0}
  have heq : {x : D.complex.Realization | x.val.support ⊆ s} = ⋂ v ∈ (sᶜ : Finset (Fin D.n)), f v := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_compl,f]
    exact ⟨fun h v hv => Finsupp.notMem_support_iff.mp (fun hx => hv (h hx)),
      fun h v hv => by_contra fun hn => (Finsupp.mem_support_iff.mp hv) (h v hn)⟩
  rw [heq]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro hv
  exact isClosed_eq ((continuous_apply v).comp (D.complex.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous) continuous_const

theorem regionCarrier_closed (U : Finset (Finset (Fin D.n))) : IsClosed (D.regionCarrier U) := by
  classical
  have heq : D.regionCarrier U = ⋃ s ∈ U, {x : D.complex.Realization | x.val.support ⊆ s} := by
    ext x
    simp [regionCarrier]
  rw [heq]
  exact isClosed_biUnion_finset fun s hs => D.supportSubset_closed s

noncomputable def planeRegion (U : Finset (Finset (Fin D.n))) : Set ℂ := D.planeEmbedding '' D.regionCarrier U
noncomputable def planeBoundary (U : Finset (Finset (Fin D.n))) : Set ℂ :=
  D.planeEmbedding '' cycleCarrier D.complex (D.incidence.boundary U)

theorem planeRegion_closed (U : Finset (Finset (Fin D.n))) : IsClosed (D.planeRegion U) :=
  D.planeEmbedding_closedEmbedding.isClosedMap _ (D.regionCarrier_closed U)

theorem planeBoundary_subset (U : Finset (Finset (Fin D.n))) : D.planeBoundary U ⊆ D.planeRegion U :=
  Set.image_mono D.boundaryCarrier_subset

/-- The boundary of a nonempty old hull with minimal even boundary is a
Jordan curve, in the actual given planar disk realization. -/
theorem planeBoundary_isJordan {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U) :
    TauCeti.IsJordanCurve (D.planeBoundary U) := by
  classical
  let C := D.incidence.boundary U
  have hc : C.Nonempty := by
    by_contra h
    exact hne.ne_empty (D.boundary_empty_implies_empty hU (Finset.not_nonempty_iff_eq_empty.mp h))
  have hC : C ⊆ D.incidence.edges := filter_subset _ _
  have hcard : ∀ e ∈ C, e.card = 2 := fun e he => ((mem_sizeFaces _ _).mp (hC he)).2
  have hfaces : ∀ f ∈ D.incidence.faces, EvenEdges id (D.incidence.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  obtain ⟨v,p,hp,hEq⟩ := minimal_even_family_is_cycle hc hcard (D.incidence.boundary_even id hfaces hU) hminimal
  exact D.plane_cycle_isJordan hC p hp hEq

/-- The actual closed hull contains the entire Jordan disk, not just its
boundary. Far-away isolated ambient vertices do not affect H1; they
also cannot fill a nonempty open subset of the plane. -/
theorem planar_hull_contains_filledHull {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U) :
    TauCeti.filledHull (D.planeBoundary U) ⊆ D.planeRegion U := by
  classical
  let C := D.planeBoundary U
  let H := D.planeRegion U
  have hJ := D.planeBoundary_isJordan hU hne hminimal
  have hC : C ⊆ H := D.planeBoundary_subset U
  have hR : C ⊆ Set.range (D.regionPlaneMap hU) := hC.trans (D.regionCarrier_subset_range hU)
  have hFull := jordan_filledHull_subset_range (D.regionPlaneMap_embedding hU) (D.region_h1_zero hU hne hminimal) hJ hR
  obtain ⟨e,heC,heI,heH⟩ := hJ.exists_homeomorph_image_sphere
  intro p hp
  by_contra hnot
  have hpI : p ∈ TauCeti.filledHull C \ C := ⟨hp,fun hpC => hnot (hC hpC)⟩
  let O := (TauCeti.filledHull C \ C) \ H
  have hO : IsOpen O := by
    change IsOpen ((TauCeti.filledHull C \ C) \ H)
    rw [← heI]
    exact (e.isOpenMap _ isOpen_ball).sdiff (D.planeRegion_closed U)
  have hpO : p ∈ O := ⟨hpI,hnot⟩
  let P := Set.range (fun v : Fin D.n => D.planeEmbedding (AbstractSimplicialComplex.vertex D.complex v))
  have hsub : O ⊆ P := by
    intro x hx
    rcases D.regionPlaneMap_range_subset hU (hFull hx.1.1) with h | h
    · exact False.elim (hx.2 h)
    · exact h
  exact (infinite_of_mem_nhds p (hO.mem_nhds hpO)).not_finite ((Set.finite_range _).subset hsub)

end DiskDomain
end RandomThresholds.LocalGlobal
