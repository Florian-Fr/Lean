import RandomThresholds.PlanarEnumerationLeftEarCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {x y z : V}

/-- Exact boundary edge replacement when the third root vertex is interior. -/
theorem interior_peel_boundary_set (hD : D.IsWeakPseudomanifold 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z}:Finset V)∈D)
    (hroot : D.IsBoundaryRidge 2 {x,y})
    (h1 : ¬ D.IsBoundaryRidge 2 {x,z})
    (h2 : ¬ D.IsBoundaryRidge 2 {y,z}) :
    boundaryEdges (sdiffFacets D (simplex {x,y,z}) 2) =
      (boundaryEdges D \ {{x,y}}) ∪ {{x,z},{y,z}} := by
  have hc : ({x,y,z}:Finset V).card=3 := by simp [hxy,hxz,hyz]
  have he1 : ({x,z}:Finset V)⊆{x,y,z} := by simp [insert_subset]
  have he2 : ({y,z}:Finset V)⊆{x,y,z} := by simp
  ext r
  change (sdiffFacets D (simplex {x,y,z}) 2).IsBoundaryRidge 2 r ↔ _
  rw [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hr
    have hrc := (isRidge_iff.mp hr.1).2
    rcases (peel_boundary_edge_toggle hD hf hc hrc).mp hr with ⟨hd,hn⟩ | ⟨hs,hn⟩
    · exact Or.inl ⟨hd,fun he => hn (he.symm ▸ (by simp [insert_subset]))⟩
    · rcases triangle_pair_classification hrc hs with he | he | he
      · exact False.elim (hn (he.symm ▸ hroot))
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr he)
  · rintro (⟨hd,hn⟩ | (rfl|rfl))
    · have hrc := (isRidge_iff.mp hd.1).2
      apply (peel_boundary_edge_toggle hD hf hc hrc).mpr
      left
      refine ⟨hd,?_⟩
      intro hs
      rcases triangle_pair_classification hrc hs with he | he | he
      · exact hn he
      · exact h1 (he ▸ hd)
      · exact h2 (he ▸ hd)
    · exact (peel_boundary_edge_toggle hD hf hc (card_pair hxz)).mpr (Or.inr ⟨he1,h1⟩)
    · exact (peel_boundary_edge_toggle hD hf hc (card_pair hyz)).mpr (Or.inr ⟨he2,h2⟩)

omit [Finite V] in theorem triangle_intersection_missing_edge
    (hxz : ({x,z}:Finset V)∈D) (hyz : ({y,z}:Finset V)∈D)
    (hxy : ({x,y}:Finset V)∉D) :
    D⊓simplex {x,z,y}=simplex {z,x}⊔simplex {z,y} := by
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_sup,mem_simplex,mem_simplex,mem_simplex]
  constructor
  · rintro ⟨hf,hne,hsub⟩
    have hh : x∉f ∨ y∉f := by
      by_contra! hh
      exact hxy ((D.isRelLowerSet_faces hf).2 (insert_subset hh.1 (singleton_subset_iff.mpr hh.2)) (by simp))
    rcases hh with hh | hh
    · right; refine ⟨hne,?_⟩
      intro u hu
      have h := hsub hu
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl <;> aesop
    · left; refine ⟨hne,?_⟩
      intro u hu
      have h := hsub hu
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl <;> aesop
  · rintro (⟨hne,hsub⟩ | ⟨hne,hsub⟩)
    · exact ⟨(D.isRelLowerSet_faces hxz).2 (hsub.trans (pair_comm z x).le) hne,hne,
        hsub.trans (by simp [insert_subset])⟩
    · exact ⟨(D.isRelLowerSet_faces hyz).2 (hsub.trans (pair_comm z y).le) hne,hne,
        hsub.trans (by simp)⟩

omit [Finite V] in
/-- Fill the missing old diagonal by attaching along the two adjacent
boundary edges. This is the actual inverse of interior-third peeling. -/
theorem interior_fill_ball (hE : D.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h1 : D.IsBoundaryRidge 2 {x,z}) (h2 : D.IsBoundaryRidge 2 {y,z})
    (hn : ({x,y}:Finset V)∉D) :
    (D⊔simplex {x,y,z}).IsCombinatorialBall 2 := by
  let F := simplex ({x,y,z}:Finset V)
  have hF : F.IsCombinatorialBall 2 := isCombinatorialBall_simplex (by simp [hxy,hxz,hyz])
  have hI : D⊓F=simplex {z,x}⊔simplex {z,y} := by
    have hh := triangle_intersection_missing_edge ((isRidge_iff.mp h1.1).1) ((isRidge_iff.mp h2.1).1) hn
    simpa [F,pair_comm] using hh
  have hIb : (D⊓F).IsCombinatorialBall 1 := by rw [hI]; exact two_edge_path_ball hxz.symm hyz.symm hxy
  have hleft : D⊓F ≤ D.pseudomanifoldBoundary 2 := by
    rw [hI,pair_comm z x,pair_comm z y]
    exact sup_le (simplex_boundary_of_proper_edge h1) (simplex_boundary_of_proper_edge h2)
  have hright : D⊓F ≤ F.pseudomanifoldBoundary 2 := by
    rw [hI,pair_comm z x,pair_comm z y]
    have hh := triangle_two_edge_boundary hxy hxz hyz
    exact sup_le (simplex_boundary_of_proper_edge hh.1) (simplex_boundary_of_proper_edge hh.2)
  exact hE.sup_of_inf_isCombinatorialBall hF hIb hleft hright

#print axioms interior_peel_boundary_set
#print axioms interior_fill_ball
end RandomThresholds.PlanarEnumeration
