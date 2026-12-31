import RandomThresholds.PlanarEnumerationChordConvolution
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {x y z : V}

omit [Finite V] in theorem ear_graft_ball (hD : D.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hy : ({y}:Finset V)∉D) (hc : D.IsBoundaryRidge 2 {x,z}) :
    (D⊔simplex {x,y,z}).IsCombinatorialBall 2 := by
  have hF : (simplex ({x,y,z}:Finset V)).IsCombinatorialBall 2 := isCombinatorialBall_simplex (by simp [hxy,hxz,hyz])
  have hi := disk_triangle_intersect_of_missing_vertex (isRidge_iff.mp hc.1).1 hy
  have hI : (D⊓simplex {x,y,z}).IsCombinatorialBall 1 := by
    rw [hi]
    exact isCombinatorialBall_simplex (card_pair hxz)
  exact hD.sup_of_inf_isCombinatorialBall hF hI
    (hi.symm ▸ simplex_boundary_of_proper_edge hc)
    (hi.symm ▸ simplex_boundary_of_proper_edge (triangle_two_edge_boundary hxy hxz hyz).1)

omit [Finite V] in theorem ear_graft_boundary_set (hD : D.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hy : ({y}:Finset V)∉D) (hc : D.IsBoundaryRidge 2 {x,z}) :
    boundaryEdges (D⊔simplex {x,y,z}) =
      (boundaryEdges D \ {{x,z}}) ∪ {{x,y},{y,z}} := by
  let F := simplex ({x,y,z}:Finset V)
  let K := D⊔F
  have hi := disk_triangle_intersect_of_missing_vertex (isRidge_iff.mp hc.1).1 hy
  have hf3 : ({x,y,z}:Finset V).card=3 := by simp [hxy,hxz,hyz]
  have hrootF := triangle_root_boundary hxy hxz hyz
  have hotherF := (triangle_two_edge_boundary hxy hxz hyz).2
  have hxyD : ({x,y}:Finset V)∉D := fun h => hy ((D.isRelLowerSet_faces h).2 (by simp) (by simp))
  have hyzD : ({y,z}:Finset V)∉D := fun h => hy ((D.isRelLowerSet_faces h).2 (by simp) (by simp))
  have hroot : K.IsBoundaryRidge 2 {x,y} := by
    change (D⊔F).IsBoundaryRidge 2 {x,y}
    rw [sup_comm,boundary_union_of_notMem (card_pair hxy) hxyD]
    exact hrootF
  have hother : K.IsBoundaryRidge 2 {y,z} := by
    change (D⊔F).IsBoundaryRidge 2 {y,z}
    rw [sup_comm,boundary_union_of_notMem (card_pair hyz) hyzD]
    exact hotherF
  have hinner : ¬ K.IsBoundaryRidge 2 {x,z} := by
    intro hm
    obtain ⟨T,hT,hsub,hTc⟩ := hD.isPure.exists_coface (isRidge_iff.mp hc.1).1
    obtain ⟨U,hU,hu⟩ := (boundary_iff_unique_incident (card_pair hxz)).mp hm
    have hTI : T∈K.incidentFacets 2 {x,z} :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inl hT),hsub,hTc⟩
    have hfI : ({x,y,z}:Finset V)∈K.incidentFacets 2 {x,z} :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩)),by simp [insert_subset],hf3⟩
    have he := (hu T hTI).trans (hu _ hfI).symm
    exact hy ((D.isRelLowerSet_faces (he ▸ hT)).2 (by simp) (by simp))
  ext r
  change K.IsBoundaryRidge 2 r ↔ _
  rw [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  have helper : r∈D → r.card=2 → r≠{x,z} → (K.IsBoundaryRidge 2 r ↔ D.IsBoundaryRidge 2 r) := by
    intro hm hcr hn
    have hnF : r∉F := by
      intro hF
      have hh : r∈D⊓F := mem_inf.mpr ⟨hm,hF⟩
      rw [show F=simplex {x,y,z} from rfl,hi,mem_simplex] at hh
      exact hn (eq_of_subset_of_card_le hh.2 (by rw [hcr,card_pair hxz]))
    exact boundary_union_of_notMem hcr hnF
  constructor
  · intro hr
    obtain ⟨hrK,hcr⟩ := isRidge_iff.mp hr.1
    rcases mem_sup.mp hrK with hD' | hF
    · have hn : r≠{x,z} := fun he => hinner (he ▸ hr)
      exact Or.inl ⟨(helper hD' hcr hn).mp hr,hn⟩
    · rcases triangle_pair_classification hcr (mem_simplex.mp hF).2 with he | he | he
      · exact Or.inr (Or.inl he)
      · exact False.elim (hinner (he ▸ hr))
      · exact Or.inr (Or.inr he)
  · rintro (⟨hd,hn⟩ | (rfl | rfl))
    · exact (helper ((isRidge_iff.mp hd.1).1) ((isRidge_iff.mp hd.1).2) hn).mpr hd
    · exact hroot
    · exact hother

theorem ear_graft_vertex_budget (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hy : ({y}:Finset V)∉D) (hc : D.IsBoundaryRidge 2 {x,z}) :
    (D⊔simplex {x,y,z}).vertices.ncard = D.vertices.ncard+1 := by
  have hxD : x∈D.vertices := (D.isRelLowerSet_faces (isRidge_iff.mp hc.1).1).2 (by simp) (by simp)
  have hzD : z∈D.vertices := (D.isRelLowerSet_faces (isRidge_iff.mp hc.1).1).2 (by simp) (by simp)
  have he : (D⊔simplex {x,y,z}).vertices = insert y D.vertices := by
    rw [vertices_sup_eq,vertices_simplex_eq]
    ext u
    simp only [Set.mem_union,Finset.mem_coe,mem_insert,mem_singleton,Set.mem_insert_iff]
    constructor
    · rintro (hu | (rfl | rfl | rfl))
      · exact Or.inr hu
      · exact Or.inr hxD
      · exact Or.inl rfl
      · exact Or.inr hzD
    · rintro (rfl|hu)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl hu
  rw [he,Set.ncard_insert_of_notMem (show y∉D.vertices from hy)]

#print axioms ear_graft_ball
#print axioms ear_graft_boundary_set
#print axioms ear_graft_vertex_budget
end RandomThresholds.PlanarEnumeration
