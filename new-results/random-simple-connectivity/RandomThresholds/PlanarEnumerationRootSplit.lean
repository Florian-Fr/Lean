import RandomThresholds.PlanarEnumerationChordRidges
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {a x y z : V}

/-- Boundary-third root triangle with both other edges proper chords:
after peeling, the two residual triangulated disks exist with exact
intersections along the root triangle and its third vertex. -/
theorem root_triangle_two_chords (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z} : Finset V) ∈ D)
    (hroot : D.IsBoundaryRidge 2 {x,y})
    (hz : ({z} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hx : ¬ D.IsBoundaryRidge 2 {x,z})
    (hy : ¬ D.IsBoundaryRidge 2 {y,z}) :
    ∃ A B : PC V,
      A.IsCombinatorialBall 2 ∧ B.IsCombinatorialBall 2 ∧
      A ⊔ B ⊔ simplex {x,y,z} = D ∧
      A ⊓ B = simplex {z} ∧
      A ⊓ simplex {x,y,z} = simplex {x,z} ∧
      B ⊓ simplex {x,y,z} = simplex {y,z} ∧
      A.IsBoundaryRidge 2 {x,z} ∧ B.IsBoundaryRidge 2 {y,z} := by
  have hxb : ({x} : Finset V) ∈ D.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,{x,y},hroot,by simp⟩
  have hxzD : ({x,z} : Finset V) ∈ D :=
    (D.isRelLowerSet_faces hf).2 (by simp [insert_subset]) (by simp)
  have hxzb : ({x,z} : Finset V) ∉ D.pseudomanifoldBoundary 2 := by
    intro hm
    obtain ⟨_,r,hr,hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hm
    have he := eq_of_subset_of_card_le hsub (by rw [card_pair hxz,(isRidge_iff.mp hr.1).2])
    exact hx (he.symm ▸ hr)
  obtain ⟨P,Q,hP,hQ,hPQ,hI,_⟩ := disk_chord_cut hD ha hxb hz hxz hxzD hxzb
  have hF : ({x,y,z} : Finset V) ∈ P ∨ ({x,y,z} : Finset V) ∈ Q := by
    rw [← hPQ,mem_sup] at hf
    exact hf
  have hside : ∃ R T : PC V, R.IsCombinatorialBall 2 ∧ T.IsCombinatorialBall 2 ∧
      R ⊔ T = D ∧ R ⊓ T = simplex {x,z} ∧ ({x,y,z} : Finset V) ∈ R := by
    rcases hF with h | h
    · exact ⟨P,Q,hP,hQ,hPQ,hI,h⟩
    · exact ⟨Q,P,hQ,hP,(sup_comm _ _).trans hPQ,(inf_comm _ _).trans hI,h⟩
  obtain ⟨R,T,hR,hT,hRT,hRTI,hFR⟩ := hside
  have hWT : (R ⊔ T).IsWeakPseudomanifold 2 := hRT.symm ▸
    PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hD
  have hch := chord_boundary_both hR hT hWT (card_pair hxz) hRTI
  have hyT : ({y} : Finset V) ∉ T := by
    intro hm
    have hyR := (R.isRelLowerSet_faces hFR).2 (show ({y} : Finset V) ⊆ {x,y,z} by simp) (by simp)
    have he : ({y} : Finset V) ∈ R ⊓ T := mem_inf.mpr ⟨hyR,hm⟩
    rw [hRTI,mem_simplex] at he
    have hh := he.2 (show y ∈ ({y} : Finset V) by simp)
    simp [hxy.symm,hyz] at hh
  have hxyT : ({x,y} : Finset V) ∉ T := fun h => hyT
    ((T.isRelLowerSet_faces h).2 (by simp) (by simp))
  have hyzT : ({y,z} : Finset V) ∉ T := fun h => hyT
    ((T.isRelLowerSet_faces h).2 (by simp) (by simp))
  have hrootR : R.IsBoundaryRidge 2 {x,y} := by
    apply (boundary_union_of_notMem (card_pair hxy) hxyT).mp
    rwa [hRT]
  have hyR : ¬ R.IsBoundaryRidge 2 {y,z} := by
    intro hm
    apply hy
    rw [← hRT]
    exact (boundary_union_of_notMem (card_pair hyz) hyzT).mpr hm
  have haR : ({a} : Finset V) ∉ R := fun h => ha (hRT ▸ mem_sup.mpr (Or.inl h))
  obtain ⟨hE,hev,heI,heU,heB⟩ := root_ear_peel hR haR hxy hxz hyz hFR hrootR hch.1 hyR
  let E := sdiffFacets R (simplex {x,y,z}) 2
  have hEsub : E ≤ R := sdiffFacets_le _ _ _
  have hFsub : simplex ({x,y,z} : Finset V) ≤ R := simplex_le_of_triangle hFR
  refine ⟨T,E,hT,hE,?_,?_,?_,heI,hch.2,heB⟩
  · calc
      T ⊔ E ⊔ simplex {x,y,z} = T ⊔ (E ⊔ simplex {x,y,z}) := sup_assoc _ _ _
      _ = T ⊔ R := by rw [heU]
      _ = D := (sup_comm _ _).trans hRT
  · apply SetLike.ext
    intro f
    rw [mem_inf,mem_simplex]
    constructor
    · rintro ⟨ht,he⟩
      have hh : f∈R⊓T := mem_inf.mpr ⟨hEsub he,ht⟩
      rw [hRTI,mem_simplex] at hh
      refine ⟨hh.1,?_⟩
      intro u hu
      have h := hh.2 hu
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with rfl | rfl
      · have hm : u∈E.vertices := (E.isRelLowerSet_faces he).2 (singleton_subset_iff.mpr hu) (by simp)
        rw [hev] at hm
        exact False.elim (hm.2 (by simp))
      · rfl
    · rintro ⟨hne,hsub⟩
      have hh : f∈R⊓T := hRTI.symm ▸ mem_simplex.mpr ⟨hne,hsub.trans (by simp)⟩
      have hzy : ({y,z} : Finset V) ∈ E := (isRidge_iff.mp heB.1).1
      exact ⟨(mem_inf.mp hh).2,(E.isRelLowerSet_faces hzy).2 (hsub.trans (by simp)) hne⟩
  · apply SetLike.ext
    intro f
    rw [PreAbstractSimplicialComplex.mem_inf]
    constructor
    · rintro ⟨ht,hf⟩
      have hh : f∈R⊓T := mem_inf.mpr ⟨hFsub hf,ht⟩
      rwa [hRTI] at hh
    · intro hf
      have hh : f∈R⊓T := hRTI.symm ▸ hf
      obtain ⟨hne,hsub⟩ := mem_simplex.mp hf
      exact ⟨(mem_inf.mp hh).2,mem_simplex.mpr ⟨hne,hsub.trans (by simp [insert_subset])⟩⟩

#print axioms root_triangle_two_chords
end RandomThresholds.PlanarEnumeration
