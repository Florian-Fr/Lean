import RandomThresholds.PlanarEnumerationEarPeel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {A B D : PC V} {r e : Finset V}

omit [Finite V] [LinearOrder V] in
/-- Away from a shared chord, the triangular incidence set of one disk is
unchanged in the union. -/
theorem incident_union_of_notMem (hne : r.Nonempty) (hr : r∉B) :
    (A ⊔ B).incidentFacets 2 r = A.incidentFacets 2 r := by
  ext f
  rw [mem_incidentFacets_iff,mem_incidentFacets_iff,mem_sup]
  constructor
  · rintro ⟨hf | hf,hsub,hc⟩
    · exact ⟨hf,hsub,hc⟩
    · exact False.elim (hr ((B.isRelLowerSet_faces hf).2 hsub hne))
  · rintro ⟨hf,hsub,hc⟩
    exact ⟨Or.inl hf,hsub,hc⟩

omit [Finite V] [LinearOrder V] in theorem boundary_union_of_notMem (hc : r.card=2) (hr : r∉B) :
    (A ⊔ B).IsBoundaryRidge 2 r ↔ A.IsBoundaryRidge 2 r := by
  rw [boundary_iff_unique_incident hc,boundary_iff_unique_incident hc,
    incident_union_of_notMem (card_pos.mp (by omega)) hr]

/-- In a cut into two pure disks along a common edge, that edge is a
boundary edge of each disk. -/
theorem chord_boundary_both (hA : A.IsCombinatorialBall 2)
    (hB : B.IsCombinatorialBall 2)
    (hD : (A ⊔ B).IsWeakPseudomanifold 2)
    (he : e.card=2) (hi : A ⊓ B = simplex e) :
    A.IsBoundaryRidge 2 e ∧ B.IsBoundaryRidge 2 e := by
  have heAB : e∈A⊓B := hi.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  obtain ⟨hAe,hBe⟩ := mem_inf.mp heAB
  obtain ⟨F,hF,hsubF,hFc⟩ := hA.isPure.exists_coface hAe
  obtain ⟨G,hG,hsubG,hGc⟩ := hB.isPure.exists_coface hBe
  have hne : F≠G := by
    intro h
    have hm : F∈A⊓B := mem_inf.mpr ⟨hF,h.symm ▸ hG⟩
    rw [hi] at hm
    have hc := card_le_card (mem_simplex.mp hm).2
    rw [hFc,he] at hc; omega
  have hFI : F ∈ (A ⊔ B).incidentFacets 2 e :=
    mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inl hF),hsubF,hFc⟩
  have hGI : G ∈ (A ⊔ B).incidentFacets 2 e :=
    mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inr hG),hsubG,hGc⟩
  have hp := weak_incident_pair hD he hFI hGI hne
  constructor
  · apply (boundary_iff_unique_incident he).mpr
    refine ⟨F,mem_incidentFacets_iff.mpr ⟨hF,hsubF,hFc⟩,?_⟩
    intro T hT
    obtain ⟨hTA,hsubT,hTc⟩ := mem_incidentFacets_iff.mp hT
    have hTI : T ∈ (A ⊔ B).incidentFacets 2 e :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inl hTA),hsubT,hTc⟩
    rw [hp] at hTI
    have h' : T=F ∨ T=G := by simpa using hTI
    rcases h' with h | h
    · exact h
    · have hm : T∈A⊓B := mem_inf.mpr ⟨hTA,h.symm ▸ hG⟩
      rw [hi] at hm
      have hc := card_le_card (mem_simplex.mp hm).2
      rw [hTc,he] at hc; omega
  · apply (boundary_iff_unique_incident he).mpr
    refine ⟨G,mem_incidentFacets_iff.mpr ⟨hG,hsubG,hGc⟩,?_⟩
    intro T hT
    obtain ⟨hTB,hsubT,hTc⟩ := mem_incidentFacets_iff.mp hT
    have hTI : T ∈ (A ⊔ B).incidentFacets 2 e :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inr hTB),hsubT,hTc⟩
    rw [hp] at hTI
    have h' : T=F ∨ T=G := by simpa using hTI
    rcases h' with h | h
    · have hm : T∈A⊓B := mem_inf.mpr ⟨h.symm ▸ hF,hTB⟩
      rw [hi] at hm
      have hc := card_le_card (mem_simplex.mp hm).2
      rw [hTc,he] at hc; omega
    · exact h

#print axioms chord_boundary_both
#print axioms boundary_union_of_notMem
end RandomThresholds.PlanarEnumeration
