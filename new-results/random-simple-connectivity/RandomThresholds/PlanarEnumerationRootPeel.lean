import RandomThresholds.PlanarEnumerationDiskCatalogue
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {a x y z : V}

omit [Finite V] in theorem root_triangle_interior_intersection
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (he : ({x,y} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hz : ({z} : Finset V) ∉ D.pseudomanifoldBoundary 2) :
    simplex ({x,y,z} : Finset V) ⊓ D.pseudomanifoldBoundary 2 = simplex {x,y} := by
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_simplex,mem_simplex]
  constructor
  · rintro ⟨⟨hne,hsub⟩,hb⟩
    refine ⟨hne,?_⟩
    intro v hv
    have hh := hsub hv
    simp only [mem_insert,mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hz (((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hb).2
        (singleton_subset_iff.mpr hv) (by simp)))
  · rintro ⟨hne,hsub⟩
    exact ⟨⟨hne, hsub.trans (by simp [insert_subset])⟩,
      ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces he).2 hsub hne⟩

/-- Interior-third-vertex case in the Tutte peeling decomposition. The
root triangle can be removed, its old root edge disappears, its other
two edges become boundary, and no old vertex is lost. -/
theorem root_triangle_interior_peel (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z} : Finset V) ∈ D)
    (he : ({x,y} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hz : ({z} : Finset V) ∉ D.pseudomanifoldBoundary 2) :
    let E := sdiffFacets D (simplex {x,y,z}) 2
    E.IsCombinatorialBall 2 ∧ ({x,y} : Finset V) ∉ E ∧
    ({x,z} : Finset V) ∈ E.pseudomanifoldBoundary 2 ∧
    ({y,z} : Finset V) ∈ E.pseudomanifoldBoundary 2 ∧
    E.vertices = D.vertices ∧ E ⊔ simplex {x,y,z} = D := by
  let f : Finset V := {x,y,z}
  let E := sdiffFacets D (simplex f) 2
  have hf3 : f.card = 3 := by simp [f,hxy,hxz,hyz]
  have hxy2 : ({x,y} : Finset V).card=2 := card_pair hxy
  have hxz2 : ({x,z} : Finset V).card=2 := card_pair hxz
  have hyz2 : ({y,z} : Finset V).card=2 := card_pair hyz
  have hI : (simplex f ⊓ D.pseudomanifoldBoundary 2).IsCombinatorialBall 1 := by
    rw [show f={x,y,z} from rfl,root_triangle_interior_intersection hxy hxz hyz he hz]
    exact isCombinatorialBall_simplex hxy2
  have hE := peel_ball hD ha hf hf3 hI
  have hEr := PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hD
  have hxyr : D.IsBoundaryRidge 2 {x,y} := by
    obtain ⟨_,r,hr,hsub⟩ := mem_pseudomanifoldBoundary_iff.mp he
    have heq := eq_of_subset_of_card_le hsub (by rw [hxy2,(isRidge_iff.mp hr.1).2])
    exact heq.symm ▸ hr
  have hxyI : f ∈ D.incidentFacets 2 {x,y} :=
    mem_incidentFacets_iff.mpr ⟨hf,by simp [f,insert_subset],hf3⟩
  have hxy_absent : ({x,y} : Finset V) ∉ E := by
    intro hm
    obtain ⟨T,hT,hsub,hTc⟩ := hE.isPure.exists_coface hm
    have ht : T ∈ E.incidentFacets 2 {x,y} := mem_incidentFacets_iff.mpr ⟨hT,hsub,hTc⟩
    obtain ⟨hTD,htn⟩ := (peeled_incident_iff hf3).mp ht
    obtain ⟨g,hg,hu⟩ := (boundary_iff_unique_incident hxy2).mp hxyr
    exact htn ((hu T hTD).trans (hu f hxyI).symm)
  have hxz_nb : ¬ D.IsBoundaryRidge 2 {x,z} := by
    intro h
    apply hz
    exact mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,{x,z},h,by simp⟩
  have hyz_nb : ¬ D.IsBoundaryRidge 2 {y,z} := by
    intro h
    apply hz
    exact mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,{y,z},h,by simp⟩
  have hxzE : E.IsBoundaryRidge 2 {x,z} :=
    (peel_boundary_edge_toggle hEr hf hf3 hxz2).mpr (Or.inr ⟨by simp [insert_subset],hxz_nb⟩)
  have hyzE : E.IsBoundaryRidge 2 {y,z} :=
    (peel_boundary_edge_toggle hEr hf hf3 hyz2).mpr (Or.inr ⟨by simp,hyz_nb⟩)
  have hxzb : ({x,z} : Finset V) ∈ E.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,{x,z},hxzE,Subset.rfl⟩
  have hyzb : ({y,z} : Finset V) ∈ E.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,{y,z},hyzE,Subset.rfl⟩
  have hsup : E ⊔ simplex f = D := (sup_comm _ _).trans
    (sup_eraseFacets_eq_self hD.isPure (simplex_le_of_triangle hf))
  refine ⟨hE,hxy_absent,hxzb,hyzb,?_,hsup⟩
  have hsub : (simplex f).vertices ⊆ E.vertices := by
    rw [vertices_simplex_eq]
    intro v hv
    change v∈f at hv
    rw [mem_vertices]
    simp only [f,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (E.isRelLowerSet_faces (pseudomanifoldBoundary_le E 2 hxzb)).2 (by simp) (by simp)
    · exact (E.isRelLowerSet_faces (pseudomanifoldBoundary_le E 2 hyzb)).2 (by simp) (by simp)
    · exact (E.isRelLowerSet_faces (pseudomanifoldBoundary_le E 2 hxzb)).2 (by simp) (by simp)
  have heq := congrArg PreAbstractSimplicialComplex.vertices hsup
  rw [vertices_sup_eq,Set.union_eq_self_of_subset_right hsub] at heq
  exact heq

#print axioms root_triangle_interior_peel
end RandomThresholds.PlanarEnumeration
