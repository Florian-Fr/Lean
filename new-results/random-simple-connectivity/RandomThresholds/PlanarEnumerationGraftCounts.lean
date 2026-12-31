import RandomThresholds.PlanarEnumerationTriangleCap
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] [LinearOrder V] in theorem erase_triangle_facet_iff {K : PC V} {t f : Finset V}
    (ht : t.card=3) (hf : f.card=3) :
    f∈sdiffFacets K (simplex t) 2 ↔ f∈K ∧ f≠t := by
  constructor
  · intro hm
    refine ⟨sdiffFacets_le _ _ _ hm,?_⟩
    intro h
    exact triangle_not_erase K ht (h ▸ hm)
  · rintro ⟨hm,hn⟩
    apply mem_sdiffFacets_iff.mpr
    refine ⟨card_pos.mp (by omega),f,hm,hf,?_,Subset.rfl⟩
    intro he
    exact hn (eq_of_subset_of_card_le (mem_simplex.mp he).2 (by omega))

omit [Finite V] in theorem graft_facet_count {t : Finset V} (ht : t.card=3) (P : CappedPair t)
    (f : Finset V) :
    faceIndicator (graftTriangle ht P).sphere f+2*(if f=t then 1 else 0)=
      faceIndicator P.first f+faceIndicator P.second f := by
  classical
  have htmem : t∈P.first⊓P.second := P.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  by_cases hft : f=t
  · subst f
    simp [faceIndicator,ht,(graftTriangle ht P).missing,(mem_inf.mp htmem).1,(mem_inf.mp htmem).2]
  · rw [ite_eq_right hft,mul_zero,add_zero]
    by_cases hf : f.card=3
    · have he : f∈(graftTriangle ht P).sphere ↔ f∈P.first ∨ f∈P.second := by
        change f∈sdiffFacets P.first (simplex t) 2⊔sdiffFacets P.second (simplex t) 2 ↔ _
        simp [mem_sup,erase_triangle_facet_iff ht hf,hft]
      have hne : ¬ (f∈P.first ∧ f∈P.second) := by
        rintro ⟨h1,h2⟩
        have hm : f∈P.first⊓P.second := mem_inf.mpr ⟨h1,h2⟩
        rw [P.intersection,mem_simplex] at hm
        exact hft (eq_of_subset_of_card_le hm.2 (by omega))
      unfold faceIndicator
      rw [he]
      simp only [hf,and_true]
      by_cases h1 : f∈P.first <;> by_cases h2 : f∈P.second <;> simp_all
    · simp [faceIndicator,hf]

omit [Finite V] in theorem graft_vertices_union {t : Finset V} (ht : t.card=3) (P : CappedPair t) :
    (graftTriangle ht P).sphere.vertices=P.first.vertices∪P.second.vertices := by
  have htmem : t∈P.first⊓P.second := P.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  change (sdiffFacets P.first (simplex t) 2⊔sdiffFacets P.second (simplex t) 2).vertices=_
  rw [vertices_sup_eq,vertices_erase_triangle ht P.first_isSphere (mem_inf.mp htmem).1,
    vertices_erase_triangle ht P.second_isSphere (mem_inf.mp htmem).2]

omit [Finite V] [LinearOrder V] in theorem intersection_of_vertex_overlap {A B : PC V} {t : Finset V}
    (hI : A.vertices∩B.vertices=↑t) (ha : t∈A) (hb : t∈B) :
    A⊓B=simplex t := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hfa,hfb⟩ := mem_inf.mp hf
    refine mem_simplex.mpr ⟨(A.isRelLowerSet_faces hfa).1,?_⟩
    intro v hv
    have hm : v∈A.vertices∩B.vertices := ⟨(A.isRelLowerSet_faces hfa).2 (singleton_subset_iff.mpr hv) (by simp),
      (B.isRelLowerSet_faces hfb).2 (singleton_subset_iff.mpr hv) (by simp)⟩
    rwa [hI] at hm
  · exact le_inf (simplex_le_of_triangle ha) (simplex_le_of_triangle hb)

omit [Finite V] in theorem erase_triangle_edge_iff {K : PC V} {t e : Finset V}
    (hK : K.IsCombinatorialSphere 2) (ht : t.card=3) (hT : t∈K) (he : e.card=2) :
    e∈sdiffFacets K (simplex t) 2 ↔ e∈K := by
  constructor
  · intro hm; exact sdiffFacets_le _ _ _ hm
  · intro hm
    by_cases hsub : e⊆t
    · have hB := erase_triangle_boundary ht hK hT
      apply pseudomanifoldBoundary_le _ 2
      rw [hB]
      exact mem_simplexBoundary.mpr ⟨card_pos.mp (by omega),Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun heq => by rw [heq,ht] at he; omega⟩⟩
    · obtain ⟨f,hf,hsubf,hcf⟩ := hK.isPure.exists_coface hm
      exact mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by omega),f,hf,hcf,
        fun h => hsub (hsubf.trans (mem_simplex.mp h).2),hsubf⟩

omit [Finite V] in theorem graft_edge_iff {t e : Finset V} (ht : t.card=3)
    (P : CappedPair t) (he : e.card=2) :
    e∈(graftTriangle ht P).sphere ↔ e∈P.first ∨ e∈P.second := by
  have htmem : t∈P.first⊓P.second := P.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  change e∈sdiffFacets P.first (simplex t) 2⊔sdiffFacets P.second (simplex t) 2 ↔ _
  rw [mem_sup,erase_triangle_edge_iff P.first_isSphere ht (mem_inf.mp htmem).1 he,
    erase_triangle_edge_iff P.second_isSphere ht (mem_inf.mp htmem).2 he]

mutual
def treeHasEdge (e : Finset V) : BlockTree V → Prop
  | .node b _ ch => e∈b.sphere ∨ forestHasEdge e ch
def forestHasEdge (e : Finset V) : BlockForest V → Prop
  | .nil => False
  | .cons _ T ch => treeHasEdge e T ∨ forestHasEdge e ch
end

#print axioms graft_facet_count
#print axioms graft_vertices_union
end RandomThresholds.PlanarEnumeration
