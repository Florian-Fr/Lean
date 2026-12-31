import RandomThresholds.PlanarEnumerationBoundaryCounts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {A B D : PC V} {x y z : V}

omit [Finite V] [LinearOrder V] in theorem simplex_boundary_of_proper_edge {K : PC V}
    {e : Finset V} (h : K.IsBoundaryRidge 2 e) :
    simplex e ≤ K.pseudomanifoldBoundary 2 := by
  intro f hf
  obtain ⟨hne,hsub⟩ := mem_simplex.mp hf
  exact mem_pseudomanifoldBoundary_iff.mpr ⟨hne,e,h,hsub⟩

omit [Finite V] in theorem triangle_two_edge_boundary (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (simplex ({x,y,z} : Finset V)).IsBoundaryRidge 2 {x,z} ∧
    (simplex ({x,y,z} : Finset V)).IsBoundaryRidge 2 {y,z} := by
  have hc : ({x,y,z} : Finset V).card=3 := by simp [hxy,hxz,hyz]
  have h : ∀ r : Finset V, r.card=2 → r⊆{x,y,z} →
        (simplex ({x,y,z} : Finset V)).IsBoundaryRidge 2 r := by
    intro r hr hs
    apply (boundary_iff_unique_incident hr).mpr
    refine ⟨{x,y,z},mem_incidentFacets_iff.mpr ⟨mem_simplex.mpr ⟨by simp,Subset.rfl⟩,hs,hc⟩,?_⟩
    intro q hq
    obtain ⟨hm,_,hqc⟩ := mem_incidentFacets_iff.mp hq
    exact eq_of_subset_of_card_le (mem_simplex.mp hm).2 (by omega)
  exact ⟨h _ (card_pair hxz) (by simp [insert_subset]),h _ (card_pair hyz) (by simp)⟩

omit [Finite V] in
/-- The geometric inverse of the two-chord peeling operation: two disjoint
rooted disks joined at the prescribed boundary vertex and root triangle
form a genuine triangulated disk. -/
theorem root_triangle_graft_ball (hA : A.IsCombinatorialBall 2)
    (hB : B.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hAB : A ⊓ B = simplex {z})
    (hAF : A ⊓ simplex {x,y,z} = simplex {x,z})
    (hBF : B ⊓ simplex {x,y,z} = simplex {y,z})
    (hAc : A.IsBoundaryRidge 2 {x,z}) (hBc : B.IsBoundaryRidge 2 {y,z}) :
    (A ⊔ B ⊔ simplex {x,y,z}).IsCombinatorialBall 2 := by
  let F := simplex ({x,y,z} : Finset V)
  have hF : F.IsCombinatorialBall 2 := isCombinatorialBall_simplex (by simp [hxy,hxz,hyz])
  have hI : (A ⊓ F).IsCombinatorialBall 1 := by
    rw [show F = simplex {x,y,z} from rfl,hAF]
    exact isCombinatorialBall_simplex (card_pair hxz)
  have htri := triangle_two_edge_boundary hxy hxz hyz
  have hAFball := hA.sup_of_inf_isCombinatorialBall hF hI
    (hAF.symm ▸ simplex_boundary_of_proper_edge hAc)
    (hAF.symm ▸ simplex_boundary_of_proper_edge htri.1)
  have hABF : B ⊓ (A ⊔ F) = simplex {y,z} := by
    apply SetLike.ext
    intro f
    rw [mem_inf,mem_sup]
    constructor
    · rintro ⟨hb,ha | hf⟩
      · have hm : f∈A⊓B := mem_inf.mpr ⟨ha,hb⟩
        rw [hAB,mem_simplex] at hm
        exact mem_simplex.mpr ⟨hm.1,hm.2.trans (by simp)⟩
      · have hm : f∈B⊓F := mem_inf.mpr ⟨hb,hf⟩
        rwa [show F = simplex {x,y,z} from rfl,hBF] at hm
    · intro hm
      have hh : f∈B⊓F := hBF.symm ▸ hm
      exact ⟨(mem_inf.mp hh).1,Or.inr (mem_inf.mp hh).2⟩
  have hyzA : ({y,z} : Finset V) ∉ A := by
    intro hm
    have hf : ({y,z} : Finset V) ∈ F := mem_simplex.mpr ⟨by simp,by simp⟩
    have hh : ({y,z} : Finset V) ∈ A⊓F := mem_inf.mpr ⟨hm,hf⟩
    rw [show F = simplex {x,y,z} from rfl,hAF,mem_simplex] at hh
    have hh' := hh.2 (show y∈({y,z}:Finset V) by simp)
    simp [hxy.symm,hyz] at hh'
  have hyzAF : (A ⊔ F).IsBoundaryRidge 2 {y,z} := by
    rw [sup_comm]
    exact (boundary_union_of_notMem (card_pair hyz) hyzA).mpr htri.2
  have hIB : (B ⊓ (A ⊔ F)).IsCombinatorialBall 1 := by
    rw [hABF]; exact isCombinatorialBall_simplex (card_pair hyz)
  have hall := hB.sup_of_inf_isCombinatorialBall hAFball hIB
    (hABF.symm ▸ simplex_boundary_of_proper_edge hBc)
    (hABF.symm ▸ simplex_boundary_of_proper_edge hyzAF)
  simpa only [F,sup_assoc,sup_left_comm] using hall

theorem root_split_vertex_budget (hun : A ⊔ B ⊔ simplex {x,y,z}=D)
    (hAB : A ⊓ B = simplex {z})
    (hAc : A.IsBoundaryRidge 2 {x,z}) (hBc : B.IsBoundaryRidge 2 {y,z}) :
    D.vertices.ncard + 1 = A.vertices.ncard+B.vertices.ncard := by
  have hsub : (simplex ({x,y,z} : Finset V)).vertices ⊆ A.vertices ∪ B.vertices := by
    rw [vertices_simplex_eq]
    intro u hu
    change u∈({x,y,z} : Finset V) at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl ((A.isRelLowerSet_faces (isRidge_iff.mp hAc.1).1).2 (by simp) (by simp))
    · exact Or.inr ((B.isRelLowerSet_faces (isRidge_iff.mp hBc.1).1).2 (by simp) (by simp))
    · exact Or.inl ((A.isRelLowerSet_faces (isRidge_iff.mp hAc.1).1).2 (by simp) (by simp))
  have hU := congrArg PreAbstractSimplicialComplex.vertices hun
  rw [vertices_sup_eq,vertices_sup_eq,Set.union_eq_self_of_subset_right hsub] at hU
  have hI := congrArg PreAbstractSimplicialComplex.vertices hAB
  rw [vertices_inf_eq,vertices_simplex_eq] at hI
  have hc := Set.ncard_union_add_ncard_inter A.vertices B.vertices
  rw [hU,hI,Set.ncard_coe_finset,card_singleton] at hc
  exact hc

/-- The number of interior vertices is additive in the genuine two-disk
Tutte branch. -/
theorem root_split_interior_budget {m : ℕ} (K : OrderedDisk V m) (k : ℕ)
    (hk : 1<k) (hkn : k<m+3)
    {l r : ℕ} (P : OrderedDisk V l) (Q : OrderedDisk V r)
    (hun : P.disk ⊔ Q.disk ⊔ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} = K.disk)
    (hAB : P.disk ⊓ Q.disk = simplex {K.order (cycleIndex m k)})
    (hAF : P.disk ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 0,K.order (cycleIndex m k)})
    (hBF : Q.disk ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 1,K.order (cycleIndex m k)})
    (hAc : P.disk.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hBc : Q.disk.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)})
    (hDac : ¬ K.disk.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hDbc : ¬ K.disk.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)}) :
    l+3 = m+4-k ∧ r+3=k ∧
    K.interiorCount = P.interiorCount + Q.interiorCount := by
  have hbc := root_split_boundary_counts K k hk hkn P.isBall Q.isBall hun hAB hAF hBF hAc hBc hDac hDbc
  rw [boundaryEdges_card P,boundaryEdges_card Q] at hbc
  have hV := root_split_vertex_budget hun hAB hAc hBc
  have hleP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
  have hleQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q.disk 2))
  have hleK := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
  rw [orderedDisk_boundary_card P] at hleP
  rw [orderedDisk_boundary_card Q] at hleQ
  rw [orderedDisk_boundary_card K] at hleK
  exact ⟨hbc.1,hbc.2,by unfold OrderedDisk.interiorCount; omega⟩

#print axioms root_triangle_graft_ball
#print axioms root_split_interior_budget
end RandomThresholds.PlanarEnumeration
