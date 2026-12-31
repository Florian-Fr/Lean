import RandomThresholds.PlanarEnumerationInteriorOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

/-- The inverse of the interior-root peeling: every actual ordered
(n+1)-gon with the indicated absent chord gives an actual n-gon after
filling the root triangle. Interior count increases by one. -/
theorem interior_ordered_fill {m : ℕ} (E : OrderedDisk V (m+1))
    (hn : ({E.order 0,E.order 2}:Finset V)∉E.disk) :
    ∃ K : OrderedDisk V m,
      K.disk=E.disk⊔simplex {E.order 0,E.order 2,E.order 1} ∧
      E.order=earOrder K.order (E.order 1) ∧
      K.order=arcOrder E.order 2 (m+1+3) ∧
      E.order 1∉(K.disk.pseudomanifoldBoundary 2).vertices ∧
      E.interiorCount+1=K.interiorCount := by
  let c := E.order
  let d : Fin (m+3)→V := arcOrder c 2 (m+1+3)
  let x := c 0
  let z := c 1
  let y := c 2
  let F := simplex ({x,y,z}:Finset V)
  let D := E.disk⊔F
  have h2val : (2:Fin (m+1+3)).val=2 := by change 2%(m+1+3)=2; exact Nat.mod_eq_of_lt (by omega)
  have hxz : x≠z := fun h => fin_ne_add_one (0:Fin (m+1+3)) (E.injective h)
  have hxy : x≠y := by
    intro h
    have hh := congrArg Fin.val (E.injective h)
    change (0:Fin (m+1+3)).val=(2:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hyz : y≠z := by
    intro h
    have hh := congrArg Fin.val (E.injective h)
    change (2:Fin (m+1+3)).val=(1:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have h1 : E.disk.IsBoundaryRidge 2 {x,z} := orderedDisk_boundary_edge E 0
  have h2 : E.disk.IsBoundaryRidge 2 {y,z} := by
    have h := orderedDisk_boundary_edge E (1:Fin (m+1+3))
    have he : (1:Fin (m+1+3))+1=2 := by
      apply Fin.ext
      rw [h2val,Fin.val_add_one]
      have hne : (1:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_last] at hv
      rw [ite_eq_right hne]; rfl
    rw [he,pair_comm] at h
    exact h
  have hD : D.IsCombinatorialBall 2 := interior_fill_ball E.isBall hxy hxz hyz h1 h2 hn
  have hI : E.disk⊓F=simplex {z,x}⊔simplex {z,y} := by
    have h := triangle_intersection_missing_edge ((isRidge_iff.mp h1.1).1) ((isRidge_iff.mp h2.1).1) hn
    simpa [F,pair_comm] using h
  have hIbound : E.disk⊓F ≤ F.pseudomanifoldBoundary 2 := by
    rw [hI,pair_comm z x,pair_comm z y]
    have h := triangle_two_edge_boundary hxy hxz hyz
    exact sup_le (simplex_boundary_of_proper_edge h.1) (simplex_boundary_of_proper_edge h.2)
  have hErase : sdiffFacets D F 2=E.disk :=
    eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) E.isBall.isPure hIbound
  have hfc : ({x,y,z}:Finset V).card=3 := by simp [hxy,hxz,hyz]
  have hf : ({x,y,z}:Finset V)∈D := mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))
  have hDW := PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hD
  have hroot : D.IsBoundaryRidge 2 {x,y} := by
    by_contra H
    have h := (peel_boundary_edge_toggle hDW hf hfc (card_pair hxy)).mpr
      (Or.inr ⟨by simp [insert_subset],H⟩)
    change (sdiffFacets D F 2).IsBoundaryRidge 2 {x,y} at h
    rw [hErase] at h
    exact hn ((isRidge_iff.mp h.1).1)
  have h1D : ¬ D.IsBoundaryRidge 2 {x,z} := by
    intro h
    have hm : (sdiffFacets D F 2).IsBoundaryRidge 2 {x,z} := hErase.symm ▸ h1
    rcases (peel_boundary_edge_toggle hDW hf hfc (card_pair hxz)).mp hm with ⟨_,hn⟩ | ⟨_,hn⟩
    · exact hn (by simp [insert_subset])
    · exact hn h
  have h2D : ¬ D.IsBoundaryRidge 2 {y,z} := by
    intro h
    have hm : (sdiffFacets D F 2).IsBoundaryRidge 2 {y,z} := hErase.symm ▸ h2
    rcases (peel_boundary_edge_toggle hDW hf hfc (card_pair hyz)).mp hm with ⟨_,hn⟩ | ⟨_,hn⟩
    · exact hn (by simp)
    · exact hn h
  have heSet := interior_peel_boundary_set hDW hxy hxz hyz hf hroot h1D h2D
  change boundaryEdges (sdiffFacets D F 2)=_ at heSet
  rw [hErase] at heSet
  have hdi : Function.Injective d := arcOrder_injective E.injective (by omega) (by omega)
    (by omega) (by omega)
  have hzo : ∀ i,z≠d i := by
    intro i he
    change c 1=arcOrder c 2 (m+1+3) i at he
    rw [arcOrder] at he
    split_ifs at he with hi
    · rw [cycleIndex_wrap] at he
      exact hxz (he.symm)
    · have hne : 0 < i.val := by
        by_contra! hh
        apply hi
        apply Fin.ext
        have : i.val=0 := by omega
        simpa using this
      have hilt := i.isLt
      have hh := congrArg Fin.val (E.injective he)
      rw [cycleIndex_val_lt (by omega : 2+i.val-1 < m+1+3)] at hh
      simp at hh
      omega
  have hd0 : d 0=x := by simp [d,arcOrder,cycleIndex_wrap,x]
  have hd1 : d 1=y := by
    have he : cycleIndex (m+1) 2=2 := Fin.ext (cycleIndex_val_lt (by omega))
    simp [d,arcOrder,he,y]
  have hInv : earOrder d z=c := earOrder_remove_inverse c
  have hcycle := replace_edge_cycle_range hdi hzo
  rw [hInv,hd0,hd1] at hcycle
  have hEq : (boundaryEdges D \ {{x,y}}) ∪ {{x,z},{y,z}} =
      (cycleEdgeRange d \ {{x,y}}) ∪ {{x,z},{y,z}} := by
    rw [← heSet, boundaryEdges_orderedDisk E]
    change cycleEdgeRange c=_
    simpa [pair_comm z y] using hcycle
  have hrootRange : ({x,y}:Finset V)∈cycleEdgeRange d := ⟨0,by change ({d 0,d 1}:Finset V)={x,y}; rw [hd0,hd1]⟩
  have h1Range : ({x,z}:Finset V)∉cycleEdgeRange d := by
    rintro ⟨i,he⟩
    change ({d i,d (i+1)}:Finset V)={x,z} at he
    have hh : z∈({d i,d (i+1)}:Finset V) := he.symm ▸ (by simp)
    simp only [mem_insert,mem_singleton] at hh
    exact hh.elim (hzo i) (hzo (i+1))
  have h2Range : ({y,z}:Finset V)∉cycleEdgeRange d := by
    rintro ⟨i,he⟩
    change ({d i,d (i+1)}:Finset V)={y,z} at he
    have hh : z∈({d i,d (i+1)}:Finset V) := he.symm ▸ (by simp)
    simp only [mem_insert,mem_singleton] at hh
    exact hh.elim (hzo i) (hzo (i+1))
  have hDset : boundaryEdges D=cycleEdgeRange d := by
    ext e
    constructor
    · intro he
      by_cases h : e={x,y}
      · exact h.symm ▸ hrootRange
      have hm : e∈(boundaryEdges D \ {{x,y}})∪{{x,z},{y,z}} := Or.inl ⟨he,h⟩
      rw [hEq,Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_singleton_iff] at hm
      rcases hm with ⟨hr,_⟩ | (rfl|rfl)
      · exact hr
      · exact False.elim (h1D he)
      · exact False.elim (h2D he)
    · intro he
      by_cases h : e={x,y}
      · exact h.symm ▸ (show ({x,y}:Finset V)∈boundaryEdges D from hroot)
      have hm : e∈(cycleEdgeRange d \ {{x,y}})∪{{x,z},{y,z}} := Or.inl ⟨he,h⟩
      rw [←hEq,Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_singleton_iff] at hm
      rcases hm with ⟨hr,_⟩ | (rfl|rfl)
      · exact hr
      · exact False.elim (h1Range he)
      · exact False.elim (h2Range he)
  obtain ⟨K,hK,hKo⟩ := orderedDisk_from_edge_range hD hdi hDset
  have hV : D.vertices=E.disk.vertices := by
    change (E.disk⊔F).vertices=E.disk.vertices
    rw [vertices_sup_eq,Set.union_eq_self_of_subset_right]
    rw [show F=simplex {x,y,z} from rfl,vertices_simplex_eq]
    intro u hu
    change u∈({x,y,z}:Finset V) at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact orderedDisk_order_vertex E 0
    · exact orderedDisk_order_vertex E 2
    · exact orderedDisk_order_vertex E 1
  refine ⟨K,?_,?_,hKo,?_,?_⟩
  · rw [hK]
  · rw [hKo,hInv]
  · rw [orderedDisk_boundary_vertices K,hKo]
    rintro ⟨i,he⟩
    exact hzo i he.symm
  · unfold OrderedDisk.interiorCount
    rw [hK,hV]
    have hle := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le E.disk 2))
    rw [orderedDisk_boundary_card E] at hle
    omega

#print axioms interior_ordered_fill
end RandomThresholds.PlanarEnumeration
