import RandomThresholds.PlanarEnumerationEarOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] [LinearOrder V] in theorem earOrder_remove_inverse {m : ℕ}
    (c : Fin (m+1+3)→V) : earOrder (arcOrder (p:=m) c 2 (m+1+3)) (c 1)=c := by
  funext i
  unfold earOrder
  by_cases h0 : i.val=0
  · have hi : i=0 := Fin.ext h0
    subst i
    simp [arcOrder,cycleIndex_wrap]
  · rw [dite_eq_right h0]
    by_cases h1 : i.val=1
    · have hi : i=1 := Fin.ext h1
      subst i
      simp
    · rw [dite_eq_right h1]
      have hip : 2 ≤ i.val := by omega
      have hne : (⟨i.val-1,by have := i.isLt; omega⟩:Fin (m+3))≠0 := by
        intro hh
        have hv := congrArg Fin.val hh
        change i.val-1=0 at hv
        omega
      rw [arcOrder,ite_eq_right hne]
      have he : cycleIndex (m+1) (2+(i.val-1)-1)=i := by
        apply Fin.ext
        have hilt := i.isLt
        rw [cycleIndex_val_lt (by omega)]
        omega
      rw [he]

/-- The adjacent boundary-third case: the root triangle is an ear,
and its removal has the inherited rooted arc chart. -/
theorem ear_ordered_remove {m : ℕ} (K : OrderedDisk V (m+1)) {a : V}
    (ha : ({a}:Finset V)∉K.disk)
    (hf : ({K.order 0,K.order 1,K.order 2}:Finset V)∈K.disk) :
    ∃ P : OrderedDisk V m,
      P.disk=sdiffFacets K.disk (simplex {K.order 0,K.order 1,K.order 2}) 2 ∧
      K.disk=P.disk⊔simplex {K.order 0,K.order 1,K.order 2} ∧
      K.order=earOrder P.order (K.order 1) ∧
      P.order=arcOrder K.order 2 (m+1+3) ∧
      K.order 1∉P.disk.vertices ∧ P.interiorCount=K.interiorCount := by
  let c := K.order
  let x := c 0
  let y := c 1
  let z := c 2
  let E := sdiffFacets K.disk (simplex {x,y,z}) 2
  have h2val : (2:Fin (m+1+3)).val=2 := by change 2 % (m+1+3)=2; exact Nat.mod_eq_of_lt (by omega)
  have hxy : x≠y := fun h => fin_ne_add_one (0:Fin (m+1+3)) (K.injective h)
  have hxz : x≠z := by
    intro he
    have hh := congrArg Fin.val (K.injective he)
    change (0:Fin (m+1+3)).val=(2:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hyz : y≠z := by
    intro he
    have hh := congrArg Fin.val (K.injective he)
    change (1:Fin (m+1+3)).val=(2:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hroot : K.disk.IsBoundaryRidge 2 {x,y} := orderedDisk_boundary_edge K 0
  have hnext : K.disk.IsBoundaryRidge 2 {y,z} := by
    have h := orderedDisk_boundary_edge K (1:Fin (m+1+3))
    have he : (1:Fin (m+1+3))+1=2 := by
      apply Fin.ext
      rw [h2val,Fin.val_add_one]
      have hne : (1:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_last] at hv
      rw [ite_eq_right hne]
      rfl
    simpa only [he] using h
  have hnot : ({x,z}:Finset V)∉boundaryEdges K.disk := by
    rw [boundaryEdges_orderedDisk]
    apply pair_not_cycle_edge K.injective
    all_goals intro h; have hh := congrArg Fin.val h
    · rw [h2val] at hh; simp at hh
    · rw [h2val] at hh; simp at hh
    · have hne : (2:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have hv := congrArg Fin.val h
        rw [h2val,Fin.val_last] at hv; omega
      rw [Fin.val_add_one,ite_eq_right hne,h2val] at hh
      simp at hh
  have hnot' : ¬ K.disk.IsBoundaryRidge 2 {x,z} := hnot
  have hroot' : K.disk.IsBoundaryRidge 2 {y,x} := pair_comm x y ▸ hroot
  have hf' : ({y,x,z}:Finset V)∈K.disk := by simpa [Finset.insert_comm] using hf
  obtain ⟨hE,hV,hI,hU,hc⟩ := root_ear_peel K.isBall ha hxy.symm hyz hxz hf' hroot' hnext hnot'
  have heq : ({y,x,z}:Finset V)={x,y,z} := by ext u; simp [or_left_comm]
  rw [heq] at hV hU hI hE hc
  have hyE : ({y}:Finset V)∉E := by
    intro hm
    have hh : y∈E.vertices := hm
    rw [hV] at hh
    exact hh.2 (by simp)
  have hKset := ear_graft_boundary_set hE hxy hxz hyz hyE hc
  change boundaryEdges (E⊔simplex {x,y,z})=_ at hKset
  rw [hU] at hKset
  have hKset' : boundaryEdges E = insert {x,z} (diskEdge c '' Set.Ico 2 (m+1+3)) := by
    ext r
    rw [Set.mem_insert_iff]
    have hroot0 : diskEdge c 0={x,y} := by simp [diskEdge,cycleIndex_zero,cycleIndex_one,x,y]
    have hroot1 : diskEdge c 1={y,z} := by
      have he : cycleIndex (m+1) (1+1)=2 := Fin.ext (cycleIndex_val_lt (by omega))
      rw [diskEdge,cycleIndex_one,he]
    have hxyE : ({x,y}:Finset V)∉boundaryEdges E := fun h => hyE
      ((E.isRelLowerSet_faces (isRidge_iff.mp h.1).1).2 (by simp) (by simp))
    have hyzE : ({y,z}:Finset V)∉boundaryEdges E := fun h => hyE
      ((E.isRelLowerSet_faces (isRidge_iff.mp h.1).1).2 (by simp) (by simp))
    constructor
    · intro hr
      by_cases he : r={x,z}
      · exact Or.inl he
      · right
        have hm : r∈boundaryEdges K.disk := hKset.symm ▸
          (show r∈(boundaryEdges E \ {{x,z}})∪{{x,y},{y,z}} from Or.inl ⟨hr,he⟩)
        rw [boundaryEdges_nat_range] at hm
        obtain ⟨i,hi,rfl⟩ := hm
        change i < m+1+3 at hi
        refine ⟨i,⟨?_,hi⟩,rfl⟩
        by_contra! hn
        have hh : i=0 ∨ i=1 := by omega
        rcases hh with rfl | rfl
        · exact hxyE (hroot0 ▸ hr)
        · exact hyzE (hroot1 ▸ hr)
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact hc
      · have hh : diskEdge c i∈boundaryEdges K.disk :=
          (boundaryEdges_nat_range K).symm ▸ ⟨i,hi.2,rfl⟩
        rw [hKset,Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_singleton_iff] at hh
        rcases hh with ⟨hm,_⟩ | (he | he)
        · exact hm
        · have hv := diskEdge_injOn K.injective hi.2 (show 0 < m+1+3 by omega) (he.trans hroot0.symm)
          have := hi.1
          omega
        · have hv := diskEdge_injOn K.injective hi.2 (show 1 < m+1+3 by omega) (he.trans hroot1.symm)
          have := hi.1
          omega
  have hci : Function.Injective c := K.injective
  have hidx : c (cycleIndex (m+1) 2)=z := by
    have hh : cycleIndex (m+1) 2=2 := Fin.ext (by rw [cycleIndex_val_lt (by omega),h2val])
    rw [hh]
  have hidx' : c (cycleIndex (m+1) (m+1+3))=x := by rw [cycleIndex_wrap]
  have hset : boundaryEdges E = insert {c (cycleIndex (m+1) 2),c (cycleIndex (m+1) (m+1+3))}
      (diskEdge c '' Set.Ico 2 (m+1+3)) := by rw [hKset',hidx,hidx',pair_comm]
  obtain ⟨P,hPd,hPo⟩ := orderedDisk_from_arc (p:=m) hci hE (by omega : 0 < 2)
    (by omega : 2 < m+1+3) (by omega : m+1+3 ≤ m+1+3) (by omega : m+3=m+1+3-2+1) hset
  refine ⟨P,hPd,?_,?_,hPo,?_,?_⟩
  · rw [hPd,hU]
  · rw [hPo,earOrder_remove_inverse]
  · rw [hPd]
    exact hyE
  · unfold OrderedDisk.interiorCount
    rw [hPd,hV,Set.ncard_sdiff_singleton_of_mem (orderedDisk_order_vertex K 1)]
    omega

#print axioms ear_ordered_remove
end RandomThresholds.PlanarEnumeration
