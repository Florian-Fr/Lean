import RandomThresholds.PlanarEnumerationBrownActual
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def triangleRoot (K : OrderedDisk V 0) : Finset V := {K.order 0,K.order 1,K.order 2}

omit [Finite V] in theorem triangleRoot_card (K : OrderedDisk V 0) : (triangleRoot K).card=3 := by
  have hxy : K.order 0≠K.order 1 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hxz : K.order 0≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  have hyz : K.order 1≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
  simp [triangleRoot,hxy,hxz,hyz]

omit [Finite V] in theorem triangleRoot_boundary (K : OrderedDisk V 0) :
    K.disk.pseudomanifoldBoundary 2=simplexBoundary (triangleRoot K) := by
  apply SetLike.ext
  intro f
  rw [K.boundary,mem_simplexBoundary]
  constructor
  · rintro ⟨hne,i,hi⟩
    refine ⟨hne,?_⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · apply hi.trans
      fin_cases i <;> simp [triangleRoot,insert_subset]
    · intro h
      have hc := card_le_card hi
      rw [h,triangleRoot_card] at hc
      have hle : ({K.order i,K.order (i+1)}:Finset V).card≤2 := by
        exact (card_insert_le _ _).trans (by simp)
      omega
  · rintro ⟨hne,hsub⟩
    have hc := card_lt_card hsub
    rw [triangleRoot_card] at hc
    have hh := hsub.subset
    have hxy : K.order 0≠K.order 1 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
    have hxz : K.order 0≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
    have hyz : K.order 1≠K.order 2 := fun h => by have hh := congrArg Fin.val (K.injective h); simp at hh
    by_cases hc2 : f.card=2
    · rcases triangle_pair_classification hc2 hh with he|he|he
      · exact ⟨hne,0,by rw [he]; rfl⟩
      · exact ⟨hne,2,by rw [he,pair_comm]; rfl⟩
      · exact ⟨hne,1,by rw [he]; rfl⟩
    · have h1 : f.card=1 := by have := hne.card_pos; omega
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      have hm := hh (mem_singleton_self v)
      simp only [triangleRoot,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨hne,0,by simp⟩
      · exact ⟨hne,1,by simp⟩
      · exact ⟨hne,2,by simp⟩

omit [Finite V] in theorem triangle_root_absent (K : OrderedDisk V 0) (hc : 0<K.interiorCount) :
    triangleRoot K∉K.disk := by
  intro h
  have he := triangular_root_is_simplex K h
  unfold OrderedDisk.interiorCount at hc
  rw [he,vertices_simplex_eq,Set.ncard_coe_finset]
    at hc
  change 0<(triangleRoot K).card-3 at hc
  rw [triangleRoot_card] at hc
  omega

def capTriangle (K : OrderedDisk V 0) : PC V := K.disk⊔simplex (triangleRoot K)

omit [Finite V] in theorem capTriangle_sphere (K : OrderedDisk V 0) (hc : 0<K.interiorCount) :
    (capTriangle K).IsCombinatorialSphere 2 :=
  fill_triangle_sphere (triangleRoot_card K) K.isBall (triangleRoot_boundary K) (triangle_root_absent K hc)

omit [Finite V] in theorem capTriangle_vertices (K : OrderedDisk V 0) :
    (capTriangle K).vertices=K.disk.vertices := by
  unfold capTriangle
  rw [vertices_sup_eq,vertices_simplex_eq]
  apply Set.union_eq_self_of_subset_right
  intro v hv
  simp only [Finset.mem_coe,triangleRoot,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact orderedDisk_order_vertex K 0
  · exact orderedDisk_order_vertex K 1
  · exact orderedDisk_order_vertex K 2

omit [Finite V] in theorem uncapTriangle_inverse (K : OrderedDisk V 0) (hc : 0<K.interiorCount) :
    sdiffFacets (capTriangle K) (simplex (triangleRoot K)) 2=K.disk :=
  erase_fill_triangle (triangleRoot_card K) K.isBall (triangleRoot_boundary K) (triangle_root_absent K hc)

omit [Finite V] in theorem rootedSphere_ordered_puncture {S : PC V} (hS : S.IsCombinatorialSphere 2)
    {x y z : V} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z}:Finset V)∈S) :
    ∃ K : OrderedDisk V 0, K.disk=sdiffFacets S (simplex {x,y,z}) 2 ∧
      K.order 0=x ∧ K.order 1=y ∧ K.order 2=z ∧
      capTriangle K=S ∧ K.disk.vertices=S.vertices := by
  let t : Finset V := {x,y,z}
  have ht : t.card=3 := by simp [t,hxy,hxz,hyz]
  let D := sdiffFacets S (simplex t) 2
  have hD := hS.isCombinatorialBall_eraseFacets (by decide) (isCombinatorialBall_simplex ht) (simplex_le_of_triangle hf)
  have hB := erase_triangle_boundary ht hS hf
  have hEdges : boundaryEdges D={{x,z},{z,y},{x,y}} := by
    ext e
    change D.IsBoundaryRidge 2 e ↔ _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro he
      have hmem : e∈D.pseudomanifoldBoundary 2 :=
        mem_pseudomanifoldBoundary_iff.mpr ⟨(D.isRelLowerSet_faces (isRidge_iff.mp he.1).1).1,e,he,Subset.rfl⟩
      rw [hB,mem_simplexBoundary] at hmem
      rcases triangle_pair_classification (isRidge_iff.mp he.1).2 hmem.2.subset with h|h|h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans (pair_comm _ _)))
    · intro he
      have hc : e.card=2 := by rcases he with rfl|rfl|rfl <;> simp [hxy,hxz,hyz.symm]
      have hsub : e⊆t := by rcases he with rfl|rfl|rfl <;> simp [t,insert_subset]
      have hm : e∈D.pseudomanifoldBoundary 2 := by
        rw [hB]
        exact mem_simplexBoundary.mpr ⟨card_pos.mp (by omega),Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by rw [he,ht] at hc; omega⟩⟩
      obtain ⟨_,r,hr,hrs⟩ := mem_pseudomanifoldBoundary_iff.mp hm
      have hEq := eq_of_subset_of_card_le hrs (by rw [hc,(isRidge_iff.mp hr.1).2])
      exact hEq.symm ▸ hr
  obtain ⟨K,hK,h0,h1,h2⟩ := triangle_order_from_edges hD hxy hxz hyz hEdges
  have hroot : triangleRoot K=t := by simp [triangleRoot,t,h0,h1,h2]
  refine ⟨K,hK,h0,h1,h2,?_,?_⟩
  · unfold capTriangle
    rw [hK,hroot,sup_comm]
    exact sup_eraseFacets_eq_self hS.isPure (simplex_le_of_triangle hf)
  · rw [hK]
    exact vertices_erase_triangle ht hS hf

#print axioms capTriangle_sphere
#print axioms rootedSphere_ordered_puncture
end RandomThresholds.PlanarEnumeration
