import RandomThresholds.PlanarEnumerationPeelBoundary
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] {S : PC V} {a : V}
open TopComb TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

def vertexCone (S : PC V) (a : V) : PC V :=
  disjJoin (point a) (link S {a})

def vertexDelete (S : PC V) (a : V) : PC V :=
  sdiffFacets S (vertexCone S a) 2

theorem vertexCone_le (ha : ({a} : Finset V) ∈ S) :
    vertexCone S a ≤ S := by
  intro f hf
  rcases mem_disjJoin_iff.mp hf with hp | hl | ⟨s,hs,t,ht,he⟩
  · exact (mem_point.mp hp).symm ▸ ha
  · have hn := (link S {a}).isRelLowerSet_faces hl |>.1
    obtain ⟨_,hm⟩ := (mem_link_singleton hn).mp hl
    exact (S.isRelLowerSet_faces hm).2 (subset_insert _ _) hn
  · have hn := (link S {a}).isRelLowerSet_faces ht |>.1
    have hm := (mem_link_singleton hn).mp ht
    rw [mem_point.mp hs, singleton_union] at he
    exact he ▸ hm.2

theorem vertexCone_ball (hS : S.IsCombinatorialSphere 2) (ha : ({a} : Finset V) ∈ S) :
    (vertexCone S a).IsCombinatorialBall 2 := by
  have hL : (link S {a}).IsCombinatorialSphere 1 := by
    simpa using hS.link_isCombinatorialSphere ha (by simp)
  exact hL.disjJoin_point (fun h => ((mem_link_singleton (by simp)).mp h).1 (by simp))

theorem vertexCone_boundary (hS : S.IsCombinatorialSphere 2) (ha : ({a} : Finset V) ∈ S) :
    (vertexCone S a).pseudomanifoldBoundary 2 = link S {a} := by
  have hL : (link S {a}).IsCombinatorialSphere 1 := by
    simpa using hS.link_isCombinatorialSphere ha (by simp)
  exact hL.pseudomanifoldBoundary_disjJoin_point (fun h => ((mem_link_singleton (by simp)).mp h).1 (by simp))

theorem vertexDelete_ball (hS : S.IsCombinatorialSphere 2) (ha : ({a} : Finset V) ∈ S) :
    (vertexDelete S a).IsCombinatorialBall 2 :=
  hS.isCombinatorialBall_eraseFacets (by decide) (vertexCone_ball hS ha) (vertexCone_le ha)

theorem vertexDelete_boundary (hS : S.IsCombinatorialSphere 2) (ha : ({a} : Finset V) ∈ S) :
    (vertexDelete S a).pseudomanifoldBoundary 2 = link S {a} := by
  rw [vertexDelete,pseudomanifoldBoundary_eraseFacets (by decide) hS (vertexCone_le ha),
    vertexCone_boundary hS ha]

theorem mem_vertexDelete_iff (hS : S.IsCombinatorialSphere 2) (ha : ({a} : Finset V) ∈ S)
    {f : Finset V} : f ∈ vertexDelete S a ↔ f∈S ∧ a∉f := by
  constructor
  · intro hf
    obtain ⟨_,T,hT,_,hn,hsub⟩ := mem_sdiffFacets_iff.mp hf
    have hfS := sdiffFacets_le S (vertexCone S a) 2 hf
    refine ⟨hfS,?_⟩
    intro haf
    have haT := hsub haf
    have hTne : (T.erase a).Nonempty := by
      by_contra! h
      have hh := card_erase_of_mem haT
      have hc : (T.erase a).card = 0 := by simpa using h
      omega
    have hL : T.erase a ∈ link S {a} :=
      (mem_link_singleton hTne).mpr ⟨notMem_erase _ _,by rwa [insert_erase haT]⟩
    apply hn
    exact mem_disjJoin_iff.mpr (Or.inr (Or.inr
      ⟨{a},mem_point.mpr rfl,T.erase a,hL,by rw [singleton_union,insert_erase haT]⟩))
  · rintro ⟨hf,hn⟩
    by_cases hL : f ∈ link S {a}
    · have he := vertexDelete_boundary hS ha
      exact pseudomanifoldBoundary_le _ 2 (he.symm ▸ hL)
    · obtain ⟨T,hT,hsub,hc⟩ := hS.isPure.exists_coface hf
      refine mem_sdiffFacets_iff.mpr ⟨(S.isRelLowerSet_faces hf).1,T,hT,hc,?_,hsub⟩
      intro hC
      have hc' := (vertexCone S a).isRelLowerSet_faces hC |>.2 hsub (S.isRelLowerSet_faces hf).1
      rcases mem_disjJoin_iff.mp hc' with hp | hl | ⟨s,hs,t,ht,he⟩
      · exact hn ((mem_point.mp hp).symm ▸ (by simp))
      · exact hL hl
      · exact hn (he ▸ mem_union_left _ ((mem_point.mp hs).symm ▸ (by simp)))

#print axioms vertexDelete_ball
#print axioms mem_vertexDelete_iff
end RandomThresholds.PlanarEnumeration
