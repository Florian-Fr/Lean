import RandomThresholds.PlanarEnumerationTriangleChordOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V] {P Q : PC V} {e : Finset V}

omit [Finite V] in theorem chord_graft_boundary_set
    (hc : e.card=2) (hi : P⊓Q=simplex e)
    (hP : P.IsCombinatorialBall 2) (hQ : Q.IsCombinatorialBall 2)
    (hPe : P.IsBoundaryRidge 2 e) (hQe : Q.IsBoundaryRidge 2 e) :
    boundaryEdges (P⊔Q) = (boundaryEdges P \ {e})∪(boundaryEdges Q \ {e}) := by
  have hn : ¬ (P⊔Q).IsBoundaryRidge 2 e := by
    obtain ⟨F,hF,hsubF,hFc⟩ := hP.isPure.exists_coface (isRidge_iff.mp hPe.1).1
    obtain ⟨G,hG,hsubG,hGc⟩ := hQ.isPure.exists_coface (isRidge_iff.mp hQe.1).1
    intro h
    obtain ⟨T,_,hT⟩ := (boundary_iff_unique_incident hc).mp h
    have h1 := hT F (mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inl hF),hsubF,hFc⟩)
    have h2 := hT G (mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inr hG),hsubG,hGc⟩)
    have hm : F∈P⊓Q := mem_inf.mpr ⟨hF,(h1.trans h2.symm).symm ▸ hG⟩
    rw [hi,mem_simplex] at hm
    have hh := card_le_card hm.2
    omega
  ext r
  change (P⊔Q).IsBoundaryRidge 2 r ↔ _
  rw [Set.mem_union,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff]
  constructor
  · intro hr
    have hne : r≠e := fun he => hn (he ▸ hr)
    rcases mem_sup.mp (isRidge_iff.mp hr.1).1 with hp|hq
    · exact Or.inl ⟨(chord_side_boundary rfl hi hc hPe r).mpr (Or.inr ⟨hr,hp⟩),hne⟩
    · have hh := chord_side_boundary (sup_comm Q P) ((inf_comm Q P).trans hi) hc hQe r
      exact Or.inr ⟨hh.mpr (Or.inr ⟨hr,hq⟩),hne⟩
  · rintro (⟨hp,hne⟩|⟨hq,hne⟩)
    · exact ((chord_side_boundary rfl hi hc hPe r).mp hp).resolve_left hne |>.1
    · exact ((chord_side_boundary (sup_comm Q P) ((inf_comm Q P).trans hi) hc hQe r).mp hq).resolve_left hne |>.1

theorem triangle_chord_ordered_graft {m : ℕ} (P : OrderedDisk V 0) (Q : OrderedDisk V m)
    (h0 : P.order 0=Q.order 0) (h1 : P.order 1=Q.order 1)
    (hi : P.disk⊓Q.disk=simplex {Q.order 0,Q.order 1}) :
    ∃ K : OrderedDisk V (m+1),
      K.disk=P.disk⊔Q.disk ∧ K.order=earOrder Q.order (P.order 2) ∧
      K.interiorCount=P.interiorCount+Q.interiorCount := by
  let x := Q.order 0
  let y := Q.order 1
  let z := P.order 2
  have hxy : x≠y := fun h => fin_ne_add_one (0:Fin (m+3)) (Q.injective h)
  have hxz : x≠z := fun h => by
    have hh := congrArg Fin.val (P.injective (h0.trans h))
    simp at hh
  have hyz : y≠z := fun h => by
    have hh := congrArg Fin.val (P.injective (h1.trans h))
    simp at hh
  have hI := congrArg PreAbstractSimplicialComplex.vertices hi
  rw [vertices_inf_eq,vertices_simplex_eq] at hI
  have hzQ : z∉Q.disk.vertices := by
    intro hz
    have hm : z∈P.disk.vertices∩Q.disk.vertices := ⟨orderedDisk_order_vertex P 2,hz⟩
    rw [hI] at hm
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hm
    exact hm.elim (fun h => hxz h.symm) (fun h => hyz h.symm)
  have hPe : P.disk.IsBoundaryRidge 2 {x,y} := by
    change P.disk.IsBoundaryRidge 2 {Q.order 0,Q.order 1}
    rw [← h0,← h1]
    exact orderedDisk_boundary_edge P 0
  have hQe : Q.disk.IsBoundaryRidge 2 {x,y} := orderedDisk_boundary_edge Q 0
  have hball := P.isBall.sup_of_inf_isCombinatorialBall Q.isBall
    (hi.symm ▸ isCombinatorialBall_simplex (card_pair hxy))
    (hi.symm ▸ simplex_boundary_of_proper_edge hPe)
    (hi.symm ▸ simplex_boundary_of_proper_edge hQe)
  have hB := chord_graft_boundary_set (card_pair hxy) hi P.isBall Q.isBall hPe hQe
  have hBP : boundaryEdges P.disk={{x,z},{z,y},{x,y}} := by
    rw [boundaryEdges_orderedDisk]
    ext e
    change (∃ i : Fin 3, ({P.order i,P.order (i+1)}:Finset V)=e) ↔ _
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [h0,h1,x,y,z,Set.mem_insert_iff,Set.mem_singleton_iff,pair_comm]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      · exact ⟨2,by simp [z,x,h0,pair_comm]⟩
      · exact ⟨1,by simp [z,y,h1,pair_comm]⟩
      · exact ⟨0,by simp [x,y,h0,h1]⟩
  have hBP' : boundaryEdges P.disk \ {{x,y}}={{x,z},{y,z}} := by
    rw [hBP]
    ext e
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨h,hn⟩
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (h.trans (pair_comm _ _))
      · exact False.elim (hn h)
    · rintro (rfl|rfl)
      · refine ⟨Or.inl rfl,?_⟩
        intro he
        have hm : z∈({x,y}:Finset V) := he ▸ (by simp)
        simp at hm
        exact hm.elim (fun h => hxz h.symm) (fun h => hyz h.symm)
      · refine ⟨Or.inr (Or.inl (pair_comm _ _)),?_⟩
        intro he
        have hm : z∈({x,y}:Finset V) := he ▸ (by simp)
        simp at hm
        exact hm.elim (fun h => hxz h.symm) (fun h => hyz h.symm)
  have hzi : ∀ i,z≠Q.order i := fun i h => hzQ (h.symm ▸ orderedDisk_order_vertex Q i)
  have hC := replace_edge_cycle_range Q.injective hzi
  rw [hBP',boundaryEdges_orderedDisk] at hB
  have hset : boundaryEdges (P.disk⊔Q.disk)=cycleEdgeRange (earOrder Q.order z) := by
    rw [hB,hC,Set.union_comm]
    rw [show ({y,z}:Finset V)={z,y} from pair_comm _ _]
    rfl
  obtain ⟨K,hK,hord⟩ := orderedDisk_from_edge_range hball (earOrder_injective Q.injective hzi) hset
  have hv := Set.ncard_union_add_ncard_inter P.disk.vertices Q.disk.vertices
  rw [← vertices_sup_eq,hI,Set.ncard_coe_finset,card_pair hxy] at hv
  have hleP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
  have hleQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q.disk 2))
  rw [orderedDisk_boundary_card P] at hleP
  rw [orderedDisk_boundary_card Q] at hleQ
  refine ⟨K,hK,hord,?_⟩
  unfold OrderedDisk.interiorCount
  rw [hK]
  omega

#print axioms chord_graft_boundary_set
#print axioms triangle_chord_ordered_graft
end RandomThresholds.PlanarEnumeration
