import RandomThresholds.LocalGlobalGlueDegree

/-! In the actual replacement, each retained old edge has its old
coface degree, while all replacement and cross-collar edges have
degree two. In particular the degree-one edges are precisely the
original boundary sides retained in the exterior. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem genRegion_degree {U : Finset (Finset (Fin D.n))} (hU : ∀ f ∈ U, f∈D.complex)
    (s : Finset (Fin (D.activeVertices U).card)) (hs : s.card=2) :
    cofaceDegree (D.relabeledComplex U) s =
      D.incidence.degree (U.filter (·.card=3)) (D.relabelFace U s) := by
  rw [cofaceDegree_sizeFaces _ _ hs]
  have hf : ((sizeFaces (D.relabeledComplex U) 3).filter (fun t => s∈t.powersetCard 2)).image
      (D.relabelFace U) =
    (U.filter (·.card=3)).filter (fun t => D.relabelFace U s ∈ t.powersetCard 2) := by
    rw [← D.genRegion_triangles hU]
    ext t
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨a,⟨ha,hp⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,by simpa only [mem_powersetCard,relabelFace,map_subset_map,card_map] using hp⟩
    · rintro ⟨⟨a,ha,rfl⟩,hp⟩
      exact ⟨a,⟨ha,by simpa only [mem_powersetCard,relabelFace,map_subset_map,card_map] using hp⟩,rfl⟩
  have h := congrArg Finset.card hf
  rw [card_image_of_injective _ (D.relabelFace_injective _)] at h
  exact h

theorem degree_sdiff_add {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (e : Finset (Fin D.n)) : D.incidence.degree U e + D.incidence.degree (D.incidence.faces \ U) e =
      D.incidence.degree D.incidence.faces e := by
  rw [← D.incidence.degree_union sdiff_disjoint.symm,union_sdiff_of_subset hU]

theorem exterior_edge_old {U : Finset (Finset (Fin D.n))}
    {s : Finset (Fin (D.activeVertices (D.outsideGenerators U)).card)}
    (hs : s∈sizeFaces (D.relabeledComplex (D.outsideGenerators U)) 2) :
    D.relabelFace (D.outsideGenerators U) s∈D.incidence.edges := by
  obtain ⟨hm,hc⟩ := (mem_sizeFaces _ _).mp hs
  exact (mem_sizeFaces _ _).mpr ⟨D.regionPre_le_of_faces (D.outsideGenerators_faces U)
    (D.mem_relabeledComplex.mp hm),by rw [relabelFace,card_map,hc]⟩

theorem exterior_edge_degree {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    {s : Finset (Fin (D.activeVertices (D.outsideGenerators U)).card)}
    (hs : s∈sizeFaces (D.relabeledComplex (D.outsideGenerators U)) 2) :
    cofaceDegree (D.relabeledComplex (D.outsideGenerators U)) s +
      (if D.relabelFace (D.outsideGenerators U) s∈D.incidence.boundary U then 1 else 0) =
        D.incidence.degree D.incidence.faces (D.relabelFace (D.outsideGenerators U) s) := by
  classical
  obtain ⟨hm,hc⟩ := (mem_sizeFaces _ _).mp hs
  let e := D.relabelFace (D.outsideGenerators U) s
  rw [D.genRegion_degree (D.outsideGenerators_faces U) s hc,D.outsideGenerators_card_three]
  change D.incidence.degree (D.incidence.faces \ U) e + (if e∈D.incidence.boundary U then 1 else 0) = D.incidence.degree D.incidence.faces e
  have he : e∈D.incidence.edges := D.exterior_edge_old hs
  have hd := D.degree_sdiff_add hU e
  have hle := D.incidence.degree_le_two_of_subset (subset_rfl : D.incidence.faces ⊆ D.incidence.faces) he
  by_cases hb : e∈D.incidence.boundary U
  · rw [ite_eq_left hb]
    have hdeg := (mem_filter.mp hb).2
    omega
  · rw [ite_eq_right hb,add_zero]
    have hn : D.incidence.degree U e ≠ 1 := fun h => hb (mem_filter.mpr ⟨he,h⟩)
    have hecard : e.card=2 := by dsimp [e,relabelFace]; rw [card_map,hc]
    have hp : 0 < D.incidence.degree (D.incidence.faces \ U) e := by
      obtain ⟨_,g,hg,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hm)
      rcases mem_union.mp hg with hg|hg
      · exact card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,mem_powersetCard.mpr ⟨hsub,hecard⟩⟩⟩
      · have hge : g.card=2 := ((mem_sizeFaces _ _).mp (mem_filter.mp hg).1).2
        have heq : e=g := eq_of_subset_of_card_le hsub (by rw [hge,hecard])
        exact False.elim (hb (heq.symm ▸ hg))
    omega

namespace ActualSubdisk
variable {D} {U : Finset (Finset (Fin D.n))} {c : ℕ} (d : D.ActualSubdisk U c)

theorem exteriorRim_iff {s : Finset (Fin (D.activeVertices (D.outsideGenerators U)).card)} :
    (∃ i, s={d.outsideRim i,d.outsideRim (i+1)}) ↔ D.relabelFace (D.outsideGenerators U) s∈D.incidence.boundary U := by
  constructor
  · rintro ⟨i,rfl⟩
    have he : D.relabelFace (D.outsideGenerators U) {d.outsideRim i,d.outsideRim (i+1)} =
        (d.domain.rim i).map d.embedding := by simp [relabelFace,rim]
    rw [he]
    exact d.rim_image i
  · intro h
    rw [← d.boundaryLabels,d.domain.boundary_exact_rim,image_image] at h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    refine ⟨i,D.relabelFace_injective _ ?_⟩
    rw [← he]
    simp [relabelFace,rim]

end ActualSubdisk
end DiskDomain

namespace DiskDomain.ActualSubdisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c : ℕ}
  {γ : WeakDrawnCircle K b} (f : WeakDrawnDisk γ)
  {U : Finset (Finset (Fin f.domain.n))} (d : f.domain.ActualSubdisk U c)
  (e : WeakDrawnDisk (d.subCircle f))

theorem replacement_left_edge_degree (hU : U ⊆ f.domain.incidence.faces)
    {s : Finset (Fin (f.domain.activeVertices (f.domain.outsideGenerators U)).card)}
    (hs : s ∈ sizeFaces (f.domain.relabeledComplex (f.domain.outsideGenerators U)) 2) :
    cofaceDegree (d.replacementGluing f e).orderedGlue (s.image Sum.inl) =
      f.domain.incidence.degree f.domain.incidence.faces (f.domain.relabelFace _ s) := by
  rw [RimGluing.cofaceDegree_inl _ _ ((mem_sizeFaces _ _).mp hs).2]
  change cofaceDegree _ s + (if ∃ i, s={d.outsideRim i,d.outsideRim (i+1)} then 1 else 0) = _
  simp only [d.exteriorRim_iff]
  exact f.domain.exterior_edge_degree hU hs

theorem replacement_right_edge_degree {s : Finset (Fin e.domain.n)} (hs : s∈sizeFaces e.domain.complex 2) :
    cofaceDegree (d.replacementGluing f e).orderedGlue (s.image Sum.inr) = 2 := by
  rw [RimGluing.cofaceDegree_inr _ _ ((mem_sizeFaces _ _).mp hs).2,
    cofaceDegree_sizeFaces _ _ ((mem_sizeFaces _ _).mp hs).2]
  change e.domain.incidence.degree e.domain.incidence.faces s +
    (if ∃ i, s=e.domain.rim i then 1 else 0)=2
  have hiff : (∃ i, s=e.domain.rim i) ↔ s∈e.domain.incidence.boundary e.domain.incidence.faces := by
    rw [e.domain.boundary_exact_rim]
    exact ⟨fun ⟨i,hi⟩ => mem_image.mpr ⟨i,mem_univ _,hi.symm⟩,fun h => by
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨i,hi.symm⟩⟩
  simp only [hiff]
  have hl := e.domain.degree_le_two s hs
  have hp := e.domain.edge_in_triangle s hs
  change e.domain.incidence.degree e.domain.incidence.faces s ≤ 2 at hl
  change 0 < e.domain.incidence.degree e.domain.incidence.faces s at hp
  by_cases h : s∈e.domain.incidence.boundary e.domain.incidence.faces
  · rw [ite_eq_left h,(mem_filter.mp h).2]
  · rw [ite_eq_right h,add_zero]
    have hn : e.domain.incidence.degree e.domain.incidence.faces s ≠ 1 := fun h' => h (mem_filter.mpr ⟨hs,h'⟩)
    omega

theorem replacement_degree_bounds (hU : U ⊆ f.domain.incidence.faces)
    (s : Finset (Fin (f.domain.activeVertices (f.domain.outsideGenerators U)).card ⊕ Fin e.domain.n))
    (hs : s ∈ RimGluing.finiteFaces (d.replacementGluing f e).orderedGlue 2) :
      0 < cofaceDegree (d.replacementGluing f e).orderedGlue s ∧
      cofaceDegree (d.replacementGluing f e).orderedGlue s ≤ 2 := by
  let G := d.replacementGluing f e
  have hleft (t : Finset _) (ht : t ∈ sizeFaces (f.domain.relabeledComplex (f.domain.outsideGenerators U)) 2) :
      0 < cofaceDegree G.orderedGlue (t.image Sum.inl) ∧ cofaceDegree G.orderedGlue (t.image Sum.inl) ≤ 2 := by
    rw [show cofaceDegree G.orderedGlue (t.image Sum.inl) = _ from d.replacement_left_edge_degree f e hU ht]
    have he := f.domain.exterior_edge_old ht
    exact ⟨f.domain.edge_in_triangle _ he,f.domain.degree_le_two _ he⟩
  have hright (t : Finset _) (ht : t ∈ sizeFaces e.domain.complex 2) :
      0 < cofaceDegree G.orderedGlue (t.image Sum.inr) ∧ cofaceDegree G.orderedGlue (t.image Sum.inr) ≤ 2 := by
    rw [show cofaceDegree G.orderedGlue (t.image Sum.inr)=2 from d.replacement_right_edge_degree f e ht]
    decide
  obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
  rcases G.mem_orderedGlue.mp hm with hm|hm|hm
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inl_injective] at hc
    exact hleft t ((mem_sizeFaces _ _).mpr ⟨ht,hc⟩)
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inr_injective] at hc
    exact hright t ((mem_sizeFaces _ _).mpr ⟨ht,hc⟩)
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ G.annulusVertex.injective] at hc
    obtain ⟨⟨i,k⟩,⟨j,l⟩,hij,rfl⟩ := card_eq_two.mp hc
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;>
      rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
    · have hi : i≠j := fun h => hij (by rw [h])
      obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
      have he := indexEdge_eq_of_contains hi (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
        (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
      have hpair : ({i,j}:Finset _) = indexEdge r.2 := he.symm
      have hpair' := congrArg (fun s => s.image G.leftRim) hpair
      have heq : ({(i,(0:Fin 2)),(j,0)}:Finset _).image G.annulusVertex =
          ({G.leftRim r.2,G.leftRim (r.2+1)}:Finset _).image Sum.inl := by
        simp [indexEdge] at hpair'
        simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero]
        simpa only [image_insert,image_singleton] using congrArg (fun s => s.image (Sum.inl : Fin (f.domain.activeVertices (f.domain.outsideGenerators U)).card → _ ⊕ Fin e.domain.n)) hpair'
      rw [heq]
      exact hleft _ ((mem_sizeFaces _ _).mpr ⟨d.outsideRim_face r.2,card_pair
        (fun h => index_ne_next r.2 (d.outsideRim_injective h))⟩)
    · simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero,RimGluing.annulusVertex_one]
      rw [G.cofaceDegree_cross i j ht]
      decide
    · rw [show ({(i,(1:Fin 2)),(j,0)} : Finset (Fin (c+3) × Fin 2)) = {(j,0),(i,1)} from pair_comm _ _] at ht ⊢
      simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero,RimGluing.annulusVertex_one]
      rw [G.cofaceDegree_cross j i ht]
      decide
    · have hi : i≠j := fun h => hij (by rw [h])
      obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
      have he := indexEdge_eq_of_contains hi (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
        (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
      have hpair' := congrArg (fun s => s.image G.rightRim) he.symm
      have heq : ({(i,(1:Fin 2)),(j,1)}:Finset _).image G.annulusVertex =
          ({G.rightRim r.2,G.rightRim (r.2+1)}:Finset _).image Sum.inr := by
        simp [indexEdge] at hpair'
        simp only [image_insert,image_singleton,RimGluing.annulusVertex_one]
        simpa only [image_insert,image_singleton] using congrArg (fun s => s.image (Sum.inr : Fin e.domain.n → Fin (f.domain.activeVertices (f.domain.outsideGenerators U)).card ⊕ _)) hpair'
      rw [heq]
      exact hright _ ((mem_sizeFaces _ _).mpr ⟨e.domain.rim_face r.2,card_pair
        (fun h => index_ne_next r.2 (e.domain.boundary_inj h))⟩)

end DiskDomain.ActualSubdisk
end
end RandomThresholds.LocalGlobal
