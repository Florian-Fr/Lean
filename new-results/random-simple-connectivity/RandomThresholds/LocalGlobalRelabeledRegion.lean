import RandomThresholds.LocalGlobalPlanarHullExact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-! Exact restriction and relabeling of the actual region to a finite
abstract simplicial complex on its active vertices. No isolated ambient
vertices remain. The realization is the actual face carrier, with
barycentric coordinates transported through the vertex injection. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- The active vertices and precomplex of the old region. -/
def activeVertices (U : Finset (Finset (Fin D.n))) : Finset (Fin D.n) := U.biUnion id

def regionPre (U : Finset (Finset (Fin D.n))) : PreAbstractSimplicialComplex (Fin D.n) :=
  TauCeti.PreAbstractSimplicialComplex.ofGenerators (U : Set (Finset (Fin D.n)))

noncomputable def relabelEquiv (U : Finset (Finset (Fin D.n))) : Fin (D.activeVertices U).card ≃ ↥(D.activeVertices U) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

noncomputable def relabelVertex (U : Finset (Finset (Fin D.n))) : Fin (D.activeVertices U).card ↪ Fin D.n :=
  (D.relabelEquiv U).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

noncomputable def relabelFace (U : Finset (Finset (Fin D.n))) (s : Finset (Fin (D.activeVertices U).card)) : Finset (Fin D.n) :=
  s.map (D.relabelVertex U)

theorem relabelFace_injective (U : Finset (Finset (Fin D.n))) : Function.Injective (D.relabelFace U) := Finset.map_injective _

/-- Every active old face has an exact preimage under the new vertex
injection. -/
theorem relabelFace_surj_on_active {U : Finset (Finset (Fin D.n))} {t : Finset (Fin D.n)}
    (ht : t ⊆ D.activeVertices U) : ∃ s, D.relabelFace U s = t := by
  classical
  let e := D.relabelEquiv U
  let s := (t.subtype (· ∈ D.activeVertices U)).map e.symm.toEmbedding
  refine ⟨s,?_⟩
  ext x
  change x ∈ s.map (D.relabelVertex U) ↔ x ∈ t
  constructor
  · intro hx
    obtain ⟨v,hv,hve⟩ := mem_map.mp hx
    obtain ⟨a,ha,hav⟩ := mem_map.mp hv
    change e.symm a = v at hav
    have h : a.val = x := by change (e v).val = x at hve; rw [← hav,e.apply_symm_apply] at hve; exact hve
    exact h ▸ mem_subtype.mp ha
  · intro hx
    let a : ↥(D.activeVertices U) := ⟨x,ht hx⟩
    refine mem_map.mpr ⟨e.symm a,mem_map.mpr ⟨a,mem_subtype.mpr hx,rfl⟩,?_⟩
    change (e (e.symm a)).val = x
    simp [a]

/-- The actual active-vertex complex relabeled onto a Fin type. -/
noncomputable def relabeledComplex (U : Finset (Finset (Fin D.n))) : AbstractSimplicialComplex (Fin (D.activeVertices U).card) where
  toPreAbstractSimplicialComplex := (D.regionPre U).comap (D.relabelVertex U)
  singleton_mem := by
    intro v
    change (({v}:Finset (Fin (D.activeVertices U).card)).image (D.relabelVertex U)) ∈ D.regionPre U
    rw [image_singleton]
    obtain ⟨s,hs,hvs⟩ := mem_biUnion.mp ((D.relabelEquiv U v).property)
    exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mpr ⟨singleton_nonempty _,s,hs,singleton_subset_iff.mpr hvs⟩

theorem mem_relabeledComplex {U : Finset (Finset (Fin D.n))} {s : Finset (Fin (D.activeVertices U).card)} :
    s ∈ D.relabeledComplex U ↔ D.relabelFace U s ∈ D.regionPre U := by
  change s.image (D.relabelVertex U) ∈ D.regionPre U ↔ _
  unfold relabelFace
  rw [map_eq_image]

theorem relabel_map_eq (U : Finset (Finset (Fin D.n))) :
    (D.relabeledComplex U).toPreAbstractSimplicialComplex.map (D.relabelVertex U) = D.regionPre U := by
  classical
  ext t
  change t ∈ (D.relabeledComplex U).toPreAbstractSimplicialComplex.map (D.relabelVertex U) ↔ t ∈ D.regionPre U
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨s,hs,rfl⟩
    simpa only [relabelFace,map_eq_image] using (D.mem_relabeledComplex.mp hs)
  · intro ht
    obtain ⟨_,f,hf,htf⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp ht
    have htA : t ⊆ D.activeVertices U := fun v hv => mem_biUnion.mpr ⟨f,hf,htf hv⟩
    obtain ⟨s,heq⟩ := D.relabelFace_surj_on_active htA
    refine ⟨s,D.mem_relabeledComplex.mpr (heq.symm ▸ ht),?_⟩
    simpa only [relabelFace,map_eq_image] using heq

theorem regionPre_le {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :
    D.regionPre U ≤ D.complex.toPreAbstractSimplicialComplex := by
  apply TauCeti.PreAbstractSimplicialComplex.ofGenerators_le_iff.mpr
  intro f hf _
  exact ((mem_sizeFaces _ _).mp (hU hf)).1

theorem regionCarrier_eq_pre (U : Finset (Finset (Fin D.n))) : D.regionCarrier U =
    {x : D.complex.Realization | x.val.support ∈ D.regionPre U} := by
  ext x
  change (∃ f ∈ U, x.val.support ⊆ f) ↔ x.val.support ∈ D.regionPre U
  unfold regionPre
  rw [TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators]
  exact ⟨fun h => ⟨(D.complex.isRelLowerSet_faces (D.complex.support_mem x)).1,h⟩,fun h => h.2⟩

/-- The actual relabeled subcomplex realizes as exactly the old region
carrier. -/
noncomputable def relabeledRealizationHomeo {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :
    (D.relabeledComplex U).Realization ≃ₜ ↥(D.regionCarrier U) :=
  ((D.relabeledComplex U).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (D.relabelVertex U) (D.relabel_map_eq U) rfl (D.regionPre_le hU)).trans
      (Homeomorph.setCongr (D.regionCarrier_eq_pre U).symm)

theorem relabeledRealizationHomeo_val {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (x : (D.relabeledComplex U).Realization) : ((D.relabeledRealizationHomeo hU) x).val.val =
      Finsupp.mapDomain (D.relabelVertex U) x.val := by
  change (((D.relabeledComplex U).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (D.relabelVertex U) (D.relabel_map_eq U) rfl (D.regionPre_le hU)) x).val.val = _
  exact PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ _

/-- Exact triangle and side enumeration after relabeling. -/
theorem relabeled_triangles {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :
    (sizeFaces (D.relabeledComplex U) 3).image (D.relabelFace U) = U := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hcard⟩ := (mem_sizeFaces _ _).mp hs
    obtain ⟨_,f,hf,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hs)
    have hc : (D.relabelFace U s).card = 3 := by rw [relabelFace,card_map,hcard]
    have hEq := eq_of_subset_of_card_le hsub (by rw [hc,((mem_sizeFaces _ _).mp (hU hf)).2])
    exact hEq.symm ▸ hf
  · intro ht
    have hactive : t ⊆ D.activeVertices U := fun v hv => mem_biUnion.mpr ⟨t,ht,hv⟩
    obtain ⟨s,heq⟩ := D.relabelFace_surj_on_active hactive
    refine mem_image.mpr ⟨s,(mem_sizeFaces _ _).mpr ⟨D.mem_relabeledComplex.mpr ?_,?_⟩,heq⟩
    · rw [heq]
      exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators_of_mem ht ((D.complex.isRelLowerSet_faces ((mem_sizeFaces _ _).mp (hU ht)).1).1)
    · rw [← card_map (D.relabelVertex U),← relabelFace,heq]
      exact ((mem_sizeFaces _ _).mp (hU ht)).2

theorem relabeled_edges {U : Finset (Finset (Fin D.n))} (_hU : U ⊆ D.incidence.faces) :
    (sizeFaces (D.relabeledComplex U) 2).image (D.relabelFace U) = U.biUnion D.incidence.sides := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hcard⟩ := (mem_sizeFaces _ _).mp hs
    obtain ⟨_,f,hf,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hs)
    exact mem_biUnion.mpr ⟨f,hf,mem_powersetCard.mpr ⟨hsub,by rwa [relabelFace,card_map]⟩⟩
  · intro ht
    obtain ⟨f,hf,htf⟩ := mem_biUnion.mp ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp htf
    have hactive : t ⊆ D.activeVertices U := fun v hv => mem_biUnion.mpr ⟨f,hf,hsub hv⟩
    obtain ⟨s,heq⟩ := D.relabelFace_surj_on_active hactive
    refine mem_image.mpr ⟨s,(mem_sizeFaces _ _).mpr ⟨D.mem_relabeledComplex.mpr ?_,?_⟩,heq⟩
    · rw [heq]
      exact TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mpr ⟨card_pos.mp (by omega),f,hf,hsub⟩
    · rw [← card_map (D.relabelVertex U),← relabelFace,heq,hcard]

private theorem card_filter_image_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : Function.Injective f) (S : Finset α) (T : Finset β)
    (hEq : S.image f = T) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hiff : ∀ x, p x ↔ q (f x)) : (S.filter p).card = (T.filter q).card := by
  have h : (S.filter p).image f = T.filter q := by
    rw [← hEq]
    ext x
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨s,⟨hs,hp⟩,rfl⟩
      exact ⟨⟨s,hs,rfl⟩,(hiff s).mp hp⟩
    · rintro ⟨⟨s,hs,rfl⟩,hq⟩
      exact ⟨s,⟨hs,(hiff s).mpr hq⟩,rfl⟩
  rw [← card_image_of_injective _ hinj,h]

/-- Actual old/new coface cardinalities match exactly. -/
theorem relabeled_degree_eq {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (e : Finset (Fin (D.activeVertices U).card)) :
    ((sizeFaces (D.relabeledComplex U) 3).filter fun f => e ∈ f.powersetCard 2).card =
      D.incidence.degree U (D.relabelFace U e) := by
  classical
  change ((sizeFaces (D.relabeledComplex U) 3).filter fun f => e ∈ f.powersetCard 2).card =
    (U.filter fun f => D.relabelFace U e ∈ f.powersetCard 2).card
  apply card_filter_image_of_inj (D.relabelFace U) (D.relabelFace_injective U) _ _ (D.relabeled_triangles hU)
  intro f
  simp only [mem_powersetCard,relabelFace,map_subset_map,card_map]

/-- The relabeled complex has dimension at most two. -/
theorem relabeled_dimension_two {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :
    ∀ s ∈ D.relabeledComplex U, s.card ≤ 3 := by
  intro s hs
  obtain ⟨_,f,hf,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp (D.mem_relabeledComplex.mp hs)
  have hle := card_le_card hsub
  rw [relabelFace,card_map,((mem_sizeFaces _ _).mp (hU hf)).2] at hle
  exact hle

theorem relabeled_edge_degree_bounds {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (e : Finset (Fin (D.activeVertices U).card)) (he : e ∈ sizeFaces (D.relabeledComplex U) 2) :
    0 < ((sizeFaces (D.relabeledComplex U) 3).filter fun f => e ∈ f.powersetCard 2).card ∧
      ((sizeFaces (D.relabeledComplex U) 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2 := by
  rw [D.relabeled_degree_eq hU]
  have he' : D.relabelFace U e ∈ U.biUnion D.incidence.sides := by
    rw [← D.relabeled_edges hU]
    exact mem_image_of_mem _ he
  obtain ⟨f,hf,hef⟩ := mem_biUnion.mp he'
  exact ⟨card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hef⟩⟩,
    D.incidence.degree_le_two_of_subset hU (D.incidence.sides_subset f (hU hf) hef)⟩

noncomputable abbrev relabeledIncidence {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :=
  simplexIncidence (D.relabeledComplex U) (fun e he => (D.relabeled_edge_degree_bounds hU e he).2)

/-- Exact boundary label correspondence, using no topological arguments. -/
theorem relabeled_boundary {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces) :
    ((D.relabeledIncidence hU).boundary (D.relabeledIncidence hU).faces).image (D.relabelFace U) = D.incidence.boundary U := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hdeg⟩ := mem_filter.mp hs
    have hs' : D.relabelFace U s ∈ U.biUnion D.incidence.sides := by
      rw [← D.relabeled_edges hU]
      exact mem_image_of_mem _ hs
    obtain ⟨f,hf,hef⟩ := mem_biUnion.mp hs'
    exact mem_filter.mpr ⟨D.incidence.sides_subset f (hU hf) hef,D.relabeled_degree_eq hU s ▸ hdeg⟩
  · intro he
    obtain ⟨heE,hdeg⟩ := mem_filter.mp he
    obtain ⟨f,hf⟩ : (U.filter fun f => e ∈ D.incidence.sides f).Nonempty := card_pos.mp (by change 0 < D.incidence.degree U e; omega)
    have hem : e ∈ U.biUnion D.incidence.sides := mem_biUnion.mpr ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
    rw [← D.relabeled_edges hU] at hem
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hem
    refine mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,?_⟩,rfl⟩
    change ((sizeFaces (D.relabeledComplex U) 3).filter fun f => s ∈ f.powersetCard 2).card = 1
    rwa [D.relabeled_degree_eq hU s]

end DiskDomain
end RandomThresholds.LocalGlobal
