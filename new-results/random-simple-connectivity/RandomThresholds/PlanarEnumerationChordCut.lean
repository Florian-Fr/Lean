import RandomThresholds.PlanarEnumerationVertexDelete
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {a u v : V}

omit [Finite V] in theorem mem_diskCap_no_apex
    (_ha : ({a} : Finset V) ∉ D) {f : Finset V} (hn : a∉f) :
    f ∈ D ⊔ diskCap D a ↔ f∈D := by
  constructor
  · intro hf
    rcases mem_sup.mp hf with hf | hf
    · exact hf
    · rcases mem_disjJoin_iff.mp hf with hp | hl | ⟨s,hs,t,ht,he⟩
      · exact False.elim (hn ((mem_point.mp hp).symm ▸ (by simp)))
      · exact pseudomanifoldBoundary_le D 2 hl
      · exact False.elim (hn (he ▸ mem_union_left _ ((mem_point.mp hs).symm ▸ (by simp))))
  · exact fun h => mem_sup.mpr (Or.inl h)

omit [Finite V] in theorem chord_missing_triangle
    (ha : ({a} : Finset V) ∉ D)
    (hu : ({u} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hv : ({v} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (huv : u≠v) (hedge : ({u,v} : Finset V) ∈ D)
    (hn : ({u,v} : Finset V) ∉ D.pseudomanifoldBoundary 2) :
    MissingTriangle (D ⊔ diskCap D a) {a,u,v} := by
  have hau : a≠u := by intro h; exact ha (h.symm ▸ pseudomanifoldBoundary_le D 2 hu)
  have hav : a≠v := by intro h; exact ha (h.symm ▸ pseudomanifoldBoundary_le D 2 hv)
  refine ⟨by simp [hau,hav,huv],?_,?_⟩
  · apply triangle_boundary_le_of_edges
    · exact mem_sup.mpr (Or.inr (mem_disjJoin_iff.mpr (Or.inr (Or.inr
        ⟨{a},mem_point.mpr rfl,{u},hu,rfl⟩))))
    · exact mem_sup.mpr (Or.inr (mem_disjJoin_iff.mpr (Or.inr (Or.inr
        ⟨{a},mem_point.mpr rfl,{v},hv,rfl⟩))))
    · exact mem_sup.mpr (Or.inl hedge)
  · intro hm
    rcases mem_sup.mp hm with hd | hc
    · exact ha ((D.isRelLowerSet_faces hd).2 (by simp) (by simp))
    · rcases mem_disjJoin_iff.mp hc with hp | hb | ⟨s,hs,t,ht,he⟩
      · have hc := congrArg Finset.card (mem_point.mp hp)
        simp [hau,hav,huv] at hc
      · exact ha (pseudomanifoldBoundary_le D 2
          (((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hb).2 (by simp) (by simp)))
      · apply hn
        apply ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces ht).2
        · intro y hy
          have hy' : y ∈ ({a,u,v} : Finset V) := by
            simp only [mem_insert,mem_singleton] at hy ⊢
            tauto
          rw [← he,mem_union,mem_point.mp hs,mem_singleton] at hy'
          exact hy'.resolve_left (by
            simp only [mem_insert,mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hau.symm
            · exact hav.symm)
        · simp

/-- Cutting any actual interior chord of a triangulated disk with boundary
endpoints produces two genuine disks meeting exactly along that chord. -/
theorem disk_chord_cut (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D)
    (hu : ({u} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (hv : ({v} : Finset V) ∈ D.pseudomanifoldBoundary 2)
    (huv : u≠v) (hedge : ({u,v} : Finset V) ∈ D)
    (hn : ({u,v} : Finset V) ∉ D.pseudomanifoldBoundary 2) :
    ∃ A B : PC V, A.IsCombinatorialBall 2 ∧ B.IsCombinatorialBall 2 ∧
      A ⊔ B = D ∧ A ⊓ B = simplex {u,v} ∧
      A.pseudomanifoldBoundary 2 ⊔ B.pseudomanifoldBoundary 2 =
        D.pseudomanifoldBoundary 2 ⊔ simplex {u,v} := by
  let S := D ⊔ diskCap D a
  have hS := diskCap_sphere hD ha
  have hm := chord_missing_triangle ha hu hv huv hedge hn
  let C := triangleColoringOfSphere hS hm
  let P := C.cappedSide 0
  let Q := C.cappedSide 1
  have hP := (cappedSide_spheres C hS hm).1
  have hQ := (cappedSide_spheres C hS hm).2
  have hpq : P ⊓ Q = simplex {a,u,v} := cappedSide_intersection C hS hm
  have hPQ : P ⊔ Q = S ⊔ simplex {a,u,v} := by
    dsimp [P,Q,TriangleColoring.cappedSide]
    rw [sup_sup_sup_comm,side_union C hS,sup_idem]
  have haP : ({a} : Finset V) ∈ P := mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,by simp⟩))
  have haQ : ({a} : Finset V) ∈ Q := mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,by simp⟩))
  have hau : a≠u := by intro h; exact ha (h.symm ▸ pseudomanifoldBoundary_le D 2 hu)
  have hav : a≠v := by intro h; exact ha (h.symm ▸ pseudomanifoldBoundary_le D 2 hv)
  refine ⟨vertexDelete P a,vertexDelete Q a,vertexDelete_ball hP haP,vertexDelete_ball hQ haQ,?_ ,?_ ,?_⟩
  · apply SetLike.ext
    intro f
    rw [mem_sup,mem_vertexDelete_iff hP haP,mem_vertexDelete_iff hQ haQ]
    constructor
    · rintro (⟨hf,han⟩ | ⟨hf,han⟩)
      all_goals
        have hpm : f ∈ P ⊔ Q := mem_sup.mpr (by first | exact Or.inl hf | exact Or.inr hf)
        rw [hPQ,mem_sup] at hpm
        rcases hpm with hs | hs
        · exact (mem_diskCap_no_apex ha han).mp hs
        · obtain ⟨hne,hsub⟩ := mem_simplex.mp hs
          apply (D.isRelLowerSet_faces hedge).2 _ hne
          intro y hy
          have hh := hsub hy
          simp only [mem_insert,mem_singleton] at hh ⊢
          exact hh.resolve_left (fun he => han (he ▸ hy))
    · intro hf
      have han : a∉f := fun h => ha ((D.isRelLowerSet_faces hf).2 (singleton_subset_iff.mpr h) (by simp))
      have hpm : f ∈ P ⊔ Q := by rw [hPQ]; exact mem_sup.mpr (Or.inl (mem_sup.mpr (Or.inl hf)))
      exact (mem_sup.mp hpm).elim (fun hh => Or.inl ⟨hh,han⟩) (fun hh => Or.inr ⟨hh,han⟩)
  · apply SetLike.ext
    intro f
    rw [mem_inf,mem_vertexDelete_iff hP haP,mem_vertexDelete_iff hQ haQ,mem_simplex]
    constructor
    · rintro ⟨⟨hp,han⟩,hq,_⟩
      have hh : f ∈ P ⊓ Q := mem_inf.mpr ⟨hp,hq⟩
      rw [hpq] at hh
      obtain ⟨hne,hsub⟩ := mem_simplex.mp hh
      refine ⟨hne,?_⟩
      intro y hy
      have hy' := hsub hy
      simp only [mem_insert,mem_singleton] at hy' ⊢
      exact hy'.resolve_left (fun he => han (he ▸ hy))
    · rintro ⟨hne,hsub⟩
      have hsub' : f ⊆ ({a,u,v} : Finset V) := hsub.trans (by simp)
      have hm' : f ∈ P ⊓ Q := hpq.symm ▸ mem_simplex.mpr ⟨hne,hsub'⟩
      have han : a∉f := fun hh => by have hh' := hsub hh; simp [hau,hav] at hh'
      exact ⟨⟨(mem_inf.mp hm').1,han⟩,(mem_inf.mp hm').2,han⟩
  · rw [vertexDelete_boundary hP haP,vertexDelete_boundary hQ haQ]
    apply SetLike.ext
    intro f
    by_cases hne : f.Nonempty
    · rw [mem_sup,mem_link_singleton hne,mem_link_singleton hne,mem_sup,mem_simplex]
      have he : insert a f ∈ P ⊔ Q ↔ insert a f ∈ S ⊔ simplex {a,u,v} := by rw [hPQ]
      rw [mem_sup,mem_sup] at he
      by_cases han : a∈f
      · simp [han,hne,show f ∉ D.pseudomanifoldBoundary 2 from fun hf =>
          ha (pseudomanifoldBoundary_le D 2 (((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hf).2
            (singleton_subset_iff.mpr han) (by simp))),
          show ¬ f ⊆ ({u,v} : Finset V) from fun h => by have hh:=h han; simp [hau,hav] at hh]
      · simp only [han,not_false_eq_true,true_and,hne]
        rw [he]
        have hcap : insert a f ∈ S ↔ f∈D.pseudomanifoldBoundary 2 := by
          constructor
          · intro hh
            rcases mem_sup.mp hh with hd | hc
            · exact False.elim (ha ((D.isRelLowerSet_faces hd).2 (by simp) (by simp)))
            · rcases mem_disjJoin_iff.mp hc with hp | hb | ⟨s,hs,t,ht,heq⟩
              · have heq := mem_point.mp hp
                have hh : f ⊆ {a} := by rw [← heq]; exact subset_insert _ _
                obtain ⟨y,hy⟩ := hne
                have hh' := hh hy
                rw [mem_singleton] at hh'
                exact False.elim (han (hh' ▸ hy))
              · exact False.elim (ha (pseudomanifoldBoundary_le D 2
                  (((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hb).2 (by simp) (by simp))))
              · have hsub : f ⊆ t := by
                  intro y hy
                  have hh : y ∈ insert a f := by simp [hy]
                  rw [← heq,mem_union,mem_point.mp hs,mem_singleton] at hh
                  exact hh.resolve_left (fun ee => han (ee ▸ hy))
                exact ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces ht).2 hsub hne
          · intro hf
            exact mem_sup.mpr (Or.inr (mem_disjJoin_iff.mpr (Or.inr (Or.inr
              ⟨{a},mem_point.mpr rfl,f,hf,singleton_union _ _⟩))))
        rw [hcap,mem_simplex]
        simp only [insert_nonempty,true_and]
        have hsub : f ⊆ ({a,u,v} : Finset V) ↔ f ⊆ ({u,v} : Finset V) := by
          constructor
          · intro hh y hy
            have hh' := hh hy
            simp only [mem_insert,mem_singleton] at hh' ⊢
            exact hh'.resolve_left (fun ee => han (ee ▸ hy))
          · intro hh
            exact hh.trans (by simp)
        rw [insert_subset_iff,hsub]; simp
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst f
      constructor
      · intro hh; rcases hh with hh | hh
        · exact False.elim (hne ((link P {a}).isRelLowerSet_faces hh).1)
        · exact False.elim (hne ((link Q {a}).isRelLowerSet_faces hh).1)
      · intro hh; rcases hh with hh | hh
        · exact False.elim (hne ((D.pseudomanifoldBoundary 2).isRelLowerSet_faces hh).1)
        · exact False.elim (hne ((simplex {u,v}).isRelLowerSet_faces hh).1)

#print axioms disk_chord_cut
end RandomThresholds.PlanarEnumeration
