import RandomThresholds.PlanarEnumerationRigid

/-! Root-diagonal deletion/capping on actual triangulated spheres and
quadrangular disks. This is the geometric cut preceding the classical
irreducible quadrangle enumeration. -/

namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

variable {V : Type} [LinearOrder V] [Finite V] {v x z w : V}

structure DiagonalSphere (v x z w : V) where
  sphere : PC V
  isSphere : sphere.IsCombinatorialSphere 2
  leftFace : ({v,x,z} : Finset V) ∈ sphere
  rightFace : ({v,x,w} : Finset V) ∈ sphere

structure RootQuadrangle (v x z w : V) where
  disk : PC V
  isBall : disk.IsCombinatorialBall 2
  boundary : disk.pseudomanifoldBoundary 2 = quadBoundary v x z w
  absentDiagonal : ({v,x} : Finset V) ∉ disk

omit [Finite V] in
theorem cap_le_of_faces {S : PC V} (hl : ({v,x,z} : Finset V) ∈ S)
    (hr : ({v,x,w} : Finset V) ∈ S) : cap v x z w ≤ S := by
  exact sup_le (simplex_le_of_triangle hl) (simplex_le_of_triangle hr)

omit [Finite V] in
theorem cap_intersection {D : PC V} (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    (hn : ({v,x} : Finset V) ∉ D) :
    D ⊓ cap v x z w = quadBoundary v x z w := by
  apply SetLike.ext
  intro s
  rw [mem_inf, mem_quadBoundary_iff_cap h]
  constructor
  · rintro ⟨hs,hc⟩
    exact ⟨hc,fun hsub => hn (D.isRelLowerSet_faces hs |>.2 hsub (by simp))⟩
  · intro hs
    have hb' := (mem_quadBoundary_iff_cap h).mpr hs
    rw [← hb] at hb'
    exact ⟨pseudomanifoldBoundary_le D 2 hb',hs.1⟩

def deleteDiagonal (h : Distinct4 v x z w) (S : DiagonalSphere v x z w) :
    RootQuadrangle v x z w := by
  let C := cap v x z w
  have hC : C ≤ S.sphere := cap_le_of_faces S.leftFace S.rightFace
  refine ⟨sdiffFacets S.sphere C 2, S.isSphere.isCombinatorialBall_eraseFacets
    (by decide) (cap_ball h) hC, ?_, ?_⟩
  · rw [pseudomanifoldBoundary_eraseFacets (by decide) S.isSphere hC]
    exact cap_boundary h
  · intro hd
    obtain ⟨_,F,hF,hFc,hn,hsub⟩ := mem_sdiffFacets_iff.mp hd
    have hL : ({v,x,z} : Finset V) ∈ S.sphere.incidentFacets 2 {v,x} :=
      mem_incidentFacets_iff.mpr ⟨S.leftFace,by simp [insert_subset],left_card h⟩
    have hR : ({v,x,w} : Finset V) ∈ S.sphere.incidentFacets 2 {v,x} :=
      mem_incidentFacets_iff.mpr ⟨S.rightFace,by simp [insert_subset],right_card h⟩
    have hne : ({v,x,z} : Finset V) ≠ {v,x,w} := by
      intro he
      have hz : z ∈ ({v,x,w} : Finset V) := he ▸ (by simp)
      simp [h.vz.symm,h.xz.symm,h.zw] at hz
    have hp := weak_incident_pair S.isSphere.isPseudomanifold.isWeakPseudomanifold
      (edge_card h) hL hR hne
    have hFm : F ∈ S.sphere.incidentFacets 2 {v,x} :=
      mem_incidentFacets_iff.mpr ⟨hF,hsub,hFc⟩
    rw [hp] at hFm
    have he : F = {v,x,z} ∨ F = {v,x,w} := by simpa using hFm
    rcases he with rfl | rfl
    · exact hn (mem_cap_iff.mpr ⟨by simp,Or.inl Subset.rfl⟩)
    · exact hn (mem_cap_iff.mpr ⟨by simp,Or.inr Subset.rfl⟩)

def insertDiagonal (h : Distinct4 v x z w) (D : RootQuadrangle v x z w) :
    DiagonalSphere v x z w := by
  refine ⟨D.disk ⊔ cap v x z w,?_,?_,?_⟩
  · simpa only [cap,sup_assoc] using capped_sphere h D.isBall D.boundary D.absentDiagonal
  · exact mem_sup.mpr (Or.inr (mem_cap_iff.mpr ⟨by simp,Or.inl Subset.rfl⟩))
  · exact mem_sup.mpr (Or.inr (mem_cap_iff.mpr ⟨by simp,Or.inr Subset.rfl⟩))

theorem insert_delete_diagonal (h : Distinct4 v x z w) (S : DiagonalSphere v x z w) :
    insertDiagonal h (deleteDiagonal h S) = S := by
  cases S with
  | mk S hS hL hR =>
    have he : sdiffFacets S (cap v x z w) 2 ⊔ cap v x z w = S :=
      (sup_comm _ _).trans (sup_eraseFacets_eq_self hS.isPure (cap_le_of_faces hL hR))
    unfold insertDiagonal deleteDiagonal
    simp only
    congr

theorem delete_insert_diagonal (h : Distinct4 v x z w) (D : RootQuadrangle v x z w) :
    deleteDiagonal h (insertDiagonal h D) = D := by
  cases D with
  | mk D hD hb hn =>
    have he : sdiffFacets (D ⊔ cap v x z w) (cap v x z w) 2 = D := by
      apply eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) hD.isPure
      rw [cap_intersection h hb hn,cap_boundary h]
    unfold insertDiagonal deleteDiagonal
    simp only
    congr

def diagonalCutEquiv (h : Distinct4 v x z w) :
    DiagonalSphere v x z w ≃ RootQuadrangle v x z w where
  toFun := deleteDiagonal h
  invFun := insertDiagonal h
  left_inv := insert_delete_diagonal h
  right_inv := delete_insert_diagonal h

#print axioms diagonalCutEquiv

end RandomThresholds.PlanarEnumeration
