import RandomThresholds.PlanarEnumerationPeel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {f r : Finset V}

omit [Finite V] [LinearOrder V] in theorem peeled_incident_iff (hf : f.card=3) {q : Finset V} :
    q ∈ (sdiffFacets D (simplex f) 2).incidentFacets 2 r ↔
    q ∈ D.incidentFacets 2 r ∧ q ≠ f := by
  rw [mem_incidentFacets_iff,mem_incidentFacets_iff]
  constructor
  · rintro ⟨hm,hsub,hc⟩
    obtain ⟨_,T,hT,hTc,hn,hqT⟩ := mem_sdiffFacets_iff.mp hm
    have he := eq_of_subset_of_card_le hqT (by omega)
    subst T
    exact ⟨⟨hT,hsub,hc⟩,fun he => hn (mem_simplex.mpr ⟨by rw [he]; exact card_pos.mp (by omega),he.le⟩)⟩
  · rintro ⟨⟨hq,hsub,hc⟩,hn⟩
    refine ⟨mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by omega),q,hq,hc,?_ ,Subset.rfl⟩,hsub,hc⟩
    intro hm
    exact hn (eq_of_subset_of_card_le (mem_simplex.mp hm).2 (by omega))

omit [Finite V] [LinearOrder V] in
/-- A boundary edge of a pure 2-complex is exactly an edge with precisely
one triangular incidence; the ridge property follows automatically. -/
theorem boundary_iff_unique_incident {K : PC V} (hr : r.card=2) :
    K.IsBoundaryRidge 2 r ↔ ∃! q, q ∈ K.incidentFacets 2 r := by
  rw [isBoundaryRidge_iff_existsUnique]
  constructor
  · exact And.right
  · rintro ⟨q,hq,huniq⟩
    have h := mem_incidentFacets_iff.mp hq
    exact ⟨isRidge_iff.mpr ⟨(K.isRelLowerSet_faces h.1).2 h.2.1 (card_pos.mp (by omega)),hr⟩,q,hq,huniq⟩

/-- Deleting one actual triangle toggles exactly its three boundary edges:
an old internal edge of the triangle becomes boundary, and an old boundary
edge of the triangle disappears. Other boundary edges are unchanged. -/
theorem peel_boundary_edge_toggle (hD : D.IsWeakPseudomanifold 2)
    (hf : f∈D) (hfc : f.card=3) (hr : r.card=2) :
    (sdiffFacets D (simplex f) 2).IsBoundaryRidge 2 r ↔
    (D.IsBoundaryRidge 2 r ∧ ¬ r ⊆ f) ∨
    (r ⊆ f ∧ ¬ D.IsBoundaryRidge 2 r) := by
  rw [boundary_iff_unique_incident hr,boundary_iff_unique_incident hr]
  by_cases hsub : r ⊆ f
  · have hfI : f ∈ D.incidentFacets 2 r := mem_incidentFacets_iff.mpr ⟨hf,hsub,hfc⟩
    simp only [hsub,not_true_eq_false,and_false,false_or,true_and]
    constructor
    · rintro ⟨q,hq,_⟩ ⟨p,hp,huniq⟩
      obtain ⟨hqD,hqn⟩ := (peeled_incident_iff hfc).mp hq
      exact hqn ((huniq q hqD).trans (huniq f hfI).symm)
    · intro hn
      have hother : ∃ q, q ∈ D.incidentFacets 2 r ∧ q ≠ f := by
        by_contra! hh
        exact hn ⟨f,hfI,hh⟩
      obtain ⟨q,hq,hqne⟩ := hother
      have hp := weak_incident_pair hD hr hq hfI hqne
      refine ⟨q,(peeled_incident_iff hfc).mpr ⟨hq,hqne⟩,?_⟩
      intro u hu
      obtain ⟨huD,hun⟩ := (peeled_incident_iff hfc).mp hu
      rw [hp] at huD
      have hh : u=q ∨ u=f := by simpa using huD
      exact hh.resolve_right hun
  · simp only [hsub,not_false_eq_true,and_true,false_and,or_false]
    have he : ∀ q, q ∈ (sdiffFacets D (simplex f) 2).incidentFacets 2 r ↔ q∈D.incidentFacets 2 r := by
      intro q
      rw [peeled_incident_iff hfc]
      exact ⟨And.left,fun hq => ⟨hq,fun he => hsub ((mem_incidentFacets_iff.mp hq).2.1.trans he.le)⟩⟩
    exact existsUnique_congr he

#print axioms peel_boundary_edge_toggle
end RandomThresholds.PlanarEnumeration
