import RandomThresholds.PlanarEnumerationTriangleChord
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem triangle_order_from_edges {P : PC V} {x y z : V}
    (hP : P.IsCombinatorialBall 2) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (he : boundaryEdges P={{x,z},{z,y},{x,y}}) :
    ∃ T : OrderedDisk V 0, T.disk=P ∧ T.order 0=x ∧ T.order 1=y ∧ T.order 2=z := by
  let c : Fin 3→V := ![x,y,z]
  have hci : Function.Injective c := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp [c,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm] at *
  have hR : cycleEdgeRange c={{x,z},{z,y},{x,y}} := by
    ext e
    change (∃ i : Fin 3, ({c i,c (i+1)}:Finset V)=e) ↔ _
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [c,Set.mem_insert_iff,Set.mem_singleton_iff,pair_comm]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      · exact ⟨2,by simp [c,pair_comm]⟩
      · exact ⟨1,by simp [c,pair_comm]⟩
      · exact ⟨0,by simp [c]⟩
  obtain ⟨T,hT,hO⟩ := orderedDisk_from_edge_range hP hci (he.trans hR.symm)
  exact ⟨T,hT,by rw [hO]; rfl,by rw [hO]; rfl,by rw [hO]; rfl⟩

/-- Cut a present 0−2 chord of a larger polygon into an actual rooted
triangle and an actual rooted complementary polygon, preserving the old
boundary order and exact total interior count. -/
theorem triangle_chord_ordered_cut {m : ℕ} (K : OrderedDisk V (m+1)) {a : V}
    (ha : ({a}:Finset V)∉K.disk)
    (hc : ({K.order 0,K.order 2}:Finset V)∈K.disk) :
    ∃ (P : OrderedDisk V 0) (Q : OrderedDisk V m),
      P.disk⊔Q.disk=K.disk ∧
      P.disk⊓Q.disk=simplex {K.order 0,K.order 2} ∧
      P.order 0=K.order 0 ∧ P.order 1=K.order 2 ∧ P.order 2=K.order 1 ∧
      Q.order=arcOrder K.order 2 (m+1+3) ∧
      K.interiorCount=P.interiorCount+Q.interiorCount := by
  let c := K.order
  let x := c 0
  let z := c 1
  let y := c 2
  have h2val : (2:Fin (m+1+3)).val=2 := by change 2%(m+1+3)=2; exact Nat.mod_eq_of_lt (by omega)
  have hxz : x≠z := fun h => fin_ne_add_one (0:Fin (m+1+3)) (K.injective h)
  have hxy : x≠y := by
    intro h
    have hh := congrArg Fin.val (K.injective h)
    change (0:Fin (m+1+3)).val=(2:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hyz : y≠z := by
    intro h
    have hh := congrArg Fin.val (K.injective h)
    change (2:Fin (m+1+3)).val=(1:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hnot : ({x,y}:Finset V)∉boundaryEdges K.disk := by
    rw [boundaryEdges_orderedDisk]
    apply pair_not_cycle_edge K.injective
    all_goals intro h; have hh := congrArg Fin.val h
    · rw [h2val] at hh; simp at hh
    · rw [h2val] at hh; simp at hh
    · have hlast : (2:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have h' := congrArg Fin.val h
        rw [h2val,Fin.val_last] at h'; omega
      rw [Fin.val_add_one,ite_eq_right hlast,h2val] at hh
      simp at hh
  have hnb : ({x,y}:Finset V)∉K.disk.pseudomanifoldBoundary 2 := by
    intro hm
    obtain ⟨_,r,hr,hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hm
    have he := eq_of_subset_of_card_le hsub (by rw [card_pair hxy,(isRidge_iff.mp hr.1).2])
    exact hnot (he.symm ▸ hr)
  have hx : ({x}:Finset V)∈K.disk.pseudomanifoldBoundary 2 := by
    rw [K.boundary]; exact ⟨by simp,0,by simp [x,c]⟩
  have hy : ({y}:Finset V)∈K.disk.pseudomanifoldBoundary 2 := by
    rw [K.boundary]; exact ⟨by simp,2,by simp [y,c]⟩
  obtain ⟨A,B,hA,hB,hu,hi,_⟩ := disk_chord_cut K.isBall ha hx hy hxy hc hnb
  have hfirst := (isRidge_iff.mp (orderedDisk_boundary_edge K 0).1).1
  have hh : ({x,z}:Finset V)∈A ∨ ({x,z}:Finset V)∈B := by
    change ({x,z}:Finset V)∈K.disk at hfirst
    rwa [←hu,mem_sup] at hfirst
  have hside : ∃ P Q : PC V, P.IsCombinatorialBall 2 ∧ Q.IsCombinatorialBall 2 ∧
      P⊔Q=K.disk ∧ P⊓Q=simplex {x,y} ∧ ({x,z}:Finset V)∈P := by
    rcases hh with h | h
    · exact ⟨A,B,hA,hB,hu,hi,h⟩
    · exact ⟨B,A,hB,hA,(sup_comm _ _).trans hu,(inf_comm _ _).trans hi,h⟩
  obtain ⟨P,Q,hP,hQ,hU,hI,hP0⟩ := hside
  have hWU : (P⊔Q).IsWeakPseudomanifold 2 := hU.symm ▸
    PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold K.isBall
  have hc := chord_boundary_both hP hQ hWU (card_pair hxy) hI
  have hsets := triangle_chord_arc_sets K hP hQ hU hI hc.1 hc.2 hP0
  obtain ⟨P',hP',hp0,hp1,hp2⟩ := triangle_order_from_edges hP hxy hxz hyz hsets.1
  have hQset : boundaryEdges Q=insert {c (cycleIndex (m+1) 2),c (cycleIndex (m+1) (m+1+3))}
      (diskEdge c '' Set.Ico 2 (m+1+3)) := by
    have he : cycleIndex (m+1) 2=2 := Fin.ext (cycleIndex_val_lt (by omega))
    rw [he,cycleIndex_wrap,pair_comm,hsets.2]
  obtain ⟨Q',hQ',hQord⟩ := orderedDisk_from_arc (p:=m) K.injective hQ (by omega : 0 < 2)
    (by omega : 2 < m+1+3) (by omega : m+1+3 ≤ m+1+3) (by omega : m+3=m+1+3-2+1) hQset
  have hvU := congrArg PreAbstractSimplicialComplex.vertices hU
  rw [vertices_sup_eq] at hvU
  have hvI := congrArg PreAbstractSimplicialComplex.vertices hI
  rw [vertices_inf_eq,vertices_simplex_eq] at hvI
  have hV := Set.ncard_union_add_ncard_inter P.vertices Q.vertices
  rw [hvU,hvI,Set.ncard_coe_finset,card_pair hxy] at hV
  refine ⟨P',Q',?_,?_,hp0,hp1,hp2,hQord,?_⟩
  · rw [hP',hQ',hU]
  · rw [hP',hQ',hI]
  · have hleP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P'.disk 2))
    have hleQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q'.disk 2))
    have hleK := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
    rw [orderedDisk_boundary_card P',hP'] at hleP
    rw [orderedDisk_boundary_card Q',hQ'] at hleQ
    rw [orderedDisk_boundary_card K] at hleK
    unfold OrderedDisk.interiorCount
    rw [hP',hQ']
    omega

#print axioms triangle_chord_ordered_cut
end RandomThresholds.PlanarEnumeration
