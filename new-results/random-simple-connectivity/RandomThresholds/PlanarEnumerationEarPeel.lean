import RandomThresholds.PlanarEnumerationEar
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {a x y z : V}

omit [Finite V] in theorem two_edge_path_ball (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (simplex ({x,y} : Finset V) ⊔ simplex {x,z}).IsCombinatorialBall 1 := by
  have hi : simplex ({x,y} : Finset V) ⊓ simplex {x,z} = simplex {x} := by
    rw [simplex_inf_simplex]
    congr 1
    ext u
    simp only [mem_inter,mem_insert,mem_singleton]
    aesop
  have hB1 := isCombinatorialBall_simplex (card_pair hxy)
  have hB2 := isCombinatorialBall_simplex (card_pair hxz)
  have hI : (simplex ({x,y} : Finset V) ⊓ simplex {x,z}).IsCombinatorialBall 0 := by
    rw [hi]
    exact isCombinatorialBall_simplex (card_singleton x)
  have hl : simplex ({x,y} : Finset V) ⊓ simplex {x,z} ≤
      (simplex {x,y}).pseudomanifoldBoundary 1 := by
    rw [hi,pseudomanifoldBoundary_simplex (by decide) (card_pair hxy)]
    intro f hf
    obtain ⟨hne,hsub⟩ := mem_simplex.mp hf
    refine mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans (by simp),?_⟩⟩
    intro he
    have hc := card_le_card hsub
    rw [he,card_pair hxy,card_singleton] at hc
    omega
  have hr : simplex ({x,y} : Finset V) ⊓ simplex {x,z} ≤
      (simplex {x,z}).pseudomanifoldBoundary 1 := by
    rw [hi,pseudomanifoldBoundary_simplex (by decide) (card_pair hxz)]
    intro f hf
    obtain ⟨hne,hsub⟩ := mem_simplex.mp hf
    refine mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans (by simp),?_⟩⟩
    intro he
    have hc := card_le_card hsub
    rw [he,card_pair hxz,card_singleton] at hc
    omega
  exact hB1.sup_of_inf_isCombinatorialBall hB2 hI hl hr

omit [Finite V] in theorem ear_boundary_intersection
    (h1 : ({x,y} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (h2 : ({x,z} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hn : ({y,z} : Finset V) ∉ D.pseudomanifoldBoundary 2) :
    simplex ({x,y,z} : Finset V) ⊓ D.pseudomanifoldBoundary 2 =
      simplex {x,y} ⊔ simplex {x,z} := by
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_sup,mem_simplex,mem_simplex,mem_simplex]
  constructor
  · rintro ⟨⟨hne,hsub⟩,hf⟩
    have hh : y∉f ∨ z∉f := by
      by_contra! hh
      exact hn (((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hf).2
        (insert_subset hh.1 (singleton_subset_iff.mpr hh.2)) (by simp))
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
    · exact ⟨⟨hne,hsub.trans (by simp [insert_subset])⟩,
        ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces h1).2 hsub hne⟩
    · exact ⟨⟨hne,hsub.trans (by simp [insert_subset])⟩,
        ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces h2).2 hsub hne⟩

theorem root_ear_peel (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z} : Finset V) ∈ D)
    (h1 : D.IsBoundaryRidge 2 {x,y}) (h2 : D.IsBoundaryRidge 2 {x,z})
    (hn : ¬ D.IsBoundaryRidge 2 {y,z}) :
    let E := sdiffFacets D (simplex {x,y,z}) 2
    E.IsCombinatorialBall 2 ∧
    E.vertices = D.vertices \ {x} ∧
    E ⊓ simplex {x,y,z} = simplex {y,z} ∧ E ⊔ simplex {x,y,z} = D ∧
    E.IsBoundaryRidge 2 {y,z} := by
  let F := simplex ({x,y,z} : Finset V)
  let E := sdiffFacets D F 2
  have hfc : ({x,y,z} : Finset V).card=3 := by simp [hxy,hxz,hyz]
  have hb1 : ({x,y} : Finset V) ∈ D.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,_,h1,Subset.rfl⟩
  have hb2 : ({x,z} : Finset V) ∈ D.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,_,h2,Subset.rfl⟩
  have hb3 : ({y,z} : Finset V) ∉ D.pseudomanifoldBoundary 2 := by
    intro hm
    obtain ⟨_,r,hr,hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hm
    have he := eq_of_subset_of_card_le hsub (by rw [card_pair hyz,(isRidge_iff.mp hr.1).2])
    exact hn (he.symm ▸ hr)
  have hI : (F ⊓ D.pseudomanifoldBoundary 2).IsCombinatorialBall 1 := by
    rw [show F=simplex {x,y,z} from rfl,ear_boundary_intersection hb1 hb2 hb3]
    exact two_edge_path_ball hxy hxz hyz
  have hE := peel_ball hD ha hf hfc hI
  have hxyz := ear_tip_removed hD hxy hxz hyz hf h1 h2
  have hyzE : E.IsBoundaryRidge 2 {y,z} :=
    (peel_boundary_edge_toggle (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hD)
      hf hfc (card_pair hyz)).mpr (Or.inr ⟨by simp,hn⟩)
  have hyzmem := (isRidge_iff.mp hyzE.1).1
  have hs : E ⊔ F = D :=
    (sup_comm _ _).trans (sup_eraseFacets_eq_self hD.isPure (simplex_le_of_triangle hf))
  have hi : E ⊓ F = simplex {y,z} := by
    apply SetLike.ext
    intro f
    rw [mem_inf]
    change f∈E ∧ f∈simplex ({x,y,z} : Finset V) ↔ _
    rw [mem_simplex,mem_simplex]
    constructor
    · rintro ⟨hfE,hne,hsub⟩
      refine ⟨hne,?_⟩
      intro u hu
      have hh := hsub hu
      simp only [mem_insert,mem_singleton] at hh ⊢
      exact hh.resolve_left (fun he => hxyz ((E.isRelLowerSet_faces hfE).2
        (singleton_subset_iff.mpr (he ▸ hu)) (by simp)))
    · rintro ⟨hne,hsub⟩
      exact ⟨(E.isRelLowerSet_faces hyzmem).2 hsub hne,hne,hsub.trans (by simp)⟩
  refine ⟨hE,?_,hi,hs,hyzE⟩
  ext u
  constructor
  · intro hu
    exact ⟨vertices_mono (sdiffFacets_le _ _ _) hu,fun hm => hxyz ((Set.mem_singleton_iff.mp hm) ▸ hu)⟩
  · rintro ⟨huD,hun⟩
    have he := congrArg PreAbstractSimplicialComplex.vertices hs
    rw [vertices_sup_eq] at he
    rw [← he] at huD
    rcases huD with hu | hu
    · exact hu
    · rw [show F=simplex {x,y,z} from rfl,vertices_simplex_eq] at hu
      have huf : u ∈ ({x,y,z} : Finset V) := hu
      simp only [mem_insert,mem_singleton] at huf
      rcases huf.resolve_left hun with rfl | rfl
      · exact (E.isRelLowerSet_faces hyzmem).2 (by simp) (by simp)
      · exact (E.isRelLowerSet_faces hyzmem).2 (by simp) (by simp)

#print axioms root_ear_peel
end RandomThresholds.PlanarEnumeration
