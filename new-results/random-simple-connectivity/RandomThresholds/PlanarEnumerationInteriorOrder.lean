import RandomThresholds.PlanarEnumerationInteriorBoundary
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

def cycleEdgeRange {m : ℕ} (c : Fin (m+3)→V) : Set (Finset V) :=
  Set.range (fun i : Fin (m+3) => ({c i,c (i+1)}:Finset V))

omit [Finite V] in theorem cycleEdgeRange_nat {m : ℕ} (c : Fin (m+3)→V) :
    cycleEdgeRange c=diskEdge c '' {i : ℕ | i < m+3} := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i.val,i.isLt,?_⟩
    unfold diskEdge
    rw [cycleIndex_succ _ _ i.isLt]
    have he : cycleIndex m i.val=i := Fin.ext (cycleIndex_val_lt i.isLt)
    rw [he]
  · rintro ⟨i,hi,rfl⟩
    change i < m+3 at hi
    refine ⟨cycleIndex m i,?_⟩
    unfold diskEdge
    rw [cycleIndex_succ _ _ hi]

omit [Finite V] in theorem replace_edge_cycle_range {m : ℕ} {c : Fin (m+3)→V} {z : V}
    (hc : Function.Injective c) (hz : ∀ i,z≠c i) :
    cycleEdgeRange (earOrder c z) =
      (cycleEdgeRange c \ {{c 0,c 1}})∪{{c 0,z},{z,c 1}} := by
  let d := earOrder c z
  have hi := earOrder_injective hc hz
  have ho := earOrder_arc c z
  have h0 : d 0=c 0 := earOrder_zero _ _
  have h1 : d 1=z := earOrder_one _ _
  have h2 : d 2=c 1 := earOrder_two _ _
  have hA : cycleEdgeRange c = insert {c 0,c 1} (diskEdge d '' Set.Ico 2 (m+1+3)) := by
    calc
      cycleEdgeRange c = cycleEdgeRange (arcOrder (p:=m) d 2 (m+1+3)) := congrArg cycleEdgeRange ho.symm
      _ = _ := by
        unfold cycleEdgeRange
        rw [arcOrder_edge_range d (by omega : 2 < m+1+3) (by omega : m+3=m+1+3-2+1),
          cycleIndex_wrap,h0,pair_comm]
        have he : cycleIndex (m+1) 2=2 := Fin.ext (cycleIndex_val_lt (by omega))
        rw [he,h2]
  have hnot : ({c 0,c 1}:Finset V)∉cycleEdgeRange d := by
    rw [← h0,← h2]
    apply pair_not_cycle_edge hi
    · intro h; have hh := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 2 < m+1+3)] at hh
    · intro h; have hh := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 2 < m+1+3)] at hh
    · intro h; have hh := congrArg Fin.val h
      have hne : (2:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have he := congrArg Fin.val h
        simp [Fin.val_last,Nat.mod_eq_of_lt (by omega : 2 < m+1+3)] at he
      rw [Fin.val_add_one,ite_eq_right hne] at hh
      simp [Nat.mod_eq_of_lt (by omega : 2 < m+1+3)] at hh
  have hremove : cycleEdgeRange c \ {{c 0,c 1}}=diskEdge d '' Set.Ico 2 (m+1+3) := by
    rw [hA]
    ext e
    rw [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨h,hn⟩
      exact h.resolve_left hn
    · intro hm
      refine ⟨Or.inr hm,?_⟩
      intro h
      subst e
      obtain ⟨i,hi,he⟩ := hm
      apply hnot
      rw [cycleEdgeRange_nat]
      exact ⟨i,hi.2,he⟩
  change cycleEdgeRange d=_
  rw [hremove,cycleEdgeRange_nat]
  ext e
  rw [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  have he0 : diskEdge d 0={c 0,z} := by simp [diskEdge,cycleIndex_zero,cycleIndex_one,h0,h1]
  have he1 : diskEdge d 1={z,c 1} := by
    have hh : cycleIndex (m+1) (1+1)=2 := Fin.ext (cycleIndex_val_lt (by omega))
    rw [diskEdge,cycleIndex_one,hh,h1,h2]
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i<m+1+3 at hi
    by_cases hh : i=0
    · subst i; exact Or.inr (Or.inl he0)
    · by_cases hh : i=1
      · subst i; exact Or.inr (Or.inr he1)
      · exact Or.inl ⟨i,⟨by omega,hi⟩,rfl⟩
  · rintro (⟨i,hi,rfl⟩ | (rfl|rfl))
    · exact ⟨i,hi.2,rfl⟩
    · exact ⟨0,(show (0:ℕ)<m+1+3 by omega),he0⟩
    · exact ⟨1,(show (1:ℕ)<m+1+3 by omega),he1⟩

omit [Finite V] in theorem orderedDisk_from_edge_range {m : ℕ} {D : PC V}
    (hD : D.IsCombinatorialBall 2) {c : Fin (m+3)→V}
    (hi : Function.Injective c) (he : boundaryEdges D=cycleEdgeRange c) :
    ∃ K : OrderedDisk V m, K.disk=D ∧ K.order=c := by
  refine ⟨⟨D,hD,c,hi,?_⟩,rfl,rfl⟩
  intro f
  rw [mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hne,r,hr,hsub⟩
    have hh : r∈boundaryEdges D := hr
    rw [he] at hh
    obtain ⟨i,rfl⟩ := hh
    exact ⟨hne,i,hsub⟩
  · rintro ⟨hne,i,hsub⟩
    have hh : ({c i,c (i+1)}:Finset V)∈cycleEdgeRange c := ⟨i,rfl⟩
    exact ⟨hne,_,(show ({c i,c (i+1)}:Finset V)∈boundaryEdges D from he.symm ▸ hh),hsub⟩

theorem interior_ordered_peel {m : ℕ} (K : OrderedDisk V m) {a z : V}
    (ha : ({a}:Finset V)∉K.disk)
    (hf : ({K.order 0,K.order 1,z}:Finset V)∈K.disk)
    (hz : z∉(K.disk.pseudomanifoldBoundary 2).vertices) :
    ∃ E : OrderedDisk V (m+1),
      E.disk=sdiffFacets K.disk (simplex {K.order 0,K.order 1,z}) 2 ∧
      E.order=earOrder K.order z ∧ ({K.order 0,K.order 1}:Finset V)∉E.disk ∧
      K.disk=E.disk⊔simplex {K.order 0,K.order 1,z} ∧
      E.interiorCount+1=K.interiorCount := by
  let x := K.order 0
  let y := K.order 1
  have hzi : ∀ i,z≠K.order i := by
    intro i h
    apply hz
    rw [orderedDisk_boundary_vertices K]
    exact ⟨i,h.symm⟩
  have hxy : x≠y := fun he => fin_ne_add_one (0:Fin (m+3)) (K.injective he)
  have hxz : x≠z := (hzi 0).symm
  have hyz : y≠z := (hzi 1).symm
  have hroot : K.disk.IsBoundaryRidge 2 {x,y} := orderedDisk_boundary_edge K 0
  have hrootb : ({x,y}:Finset V)∈K.disk.pseudomanifoldBoundary 2 :=
    mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,_,hroot,Subset.rfl⟩
  have hz' : ({z}:Finset V)∉K.disk.pseudomanifoldBoundary 2 := hz
  have h1 : ¬ K.disk.IsBoundaryRidge 2 {x,z} := fun h => hz'
    (mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,_,h,by simp⟩)
  have h2 : ¬ K.disk.IsBoundaryRidge 2 {y,z} := fun h => hz'
    (mem_pseudomanifoldBoundary_iff.mpr ⟨by simp,_,h,by simp⟩)
  obtain ⟨hE,hn,hxzE,hyzE,hV,hU⟩ := root_triangle_interior_peel K.isBall ha hxy hxz hyz hf hrootb hz'
  let E := sdiffFacets K.disk (simplex {x,y,z}) 2
  have hset := interior_peel_boundary_set (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold K.isBall)
    hxy hxz hyz hf hroot h1 h2
  rw [boundaryEdges_orderedDisk K,pair_comm y z] at hset
  rw [show ({x,z,y}:Finset V)={x,y,z} by ext u; simp [or_comm]] at hset
  have hcycle := replace_edge_cycle_range K.injective hzi
  have he : boundaryEdges E=cycleEdgeRange (earOrder K.order z) := hset.trans hcycle.symm
  obtain ⟨T,hT,hTo⟩ := orderedDisk_from_edge_range hE (earOrder_injective K.injective hzi) he
  refine ⟨T,hT,hTo,?_,?_,?_⟩
  · rw [hT]; exact hn
  · rw [hT,hU]
  · have hzD : z∈K.disk.vertices := (K.disk.isRelLowerSet_faces hf).2 (by simp) (by simp)
    have hlarge : m+3 < K.disk.vertices.ncard := by
      have hsub : (K.disk.pseudomanifoldBoundary 2).vertices ⊂ K.disk.vertices := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨vertices_mono (pseudomanifoldBoundary_le K.disk 2),?_⟩
        intro he
        exact hz (he.symm ▸ hzD)
      have hh := Set.ncard_lt_ncard hsub
      rwa [orderedDisk_boundary_card K] at hh
    unfold OrderedDisk.interiorCount
    rw [hT,hV]
    omega

#print axioms replace_edge_cycle_range
#print axioms interior_ordered_peel
end RandomThresholds.PlanarEnumeration
