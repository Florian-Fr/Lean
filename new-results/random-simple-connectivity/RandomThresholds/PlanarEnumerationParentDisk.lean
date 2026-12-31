import RandomThresholds.PlanarEnumerationParentOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem pair_not_cycle_edge {m : ℕ} {c : Fin (m+3)→V}
    (hc : Function.Injective c) {u v : Fin (m+3)} (hne : u≠v)
    (h1 : u+1≠v) (h2 : v+1≠u) :
    ({c u,c v} : Finset V) ∉ Set.range (fun i : Fin (m+3) => ({c i,c (i+1)} : Finset V)) := by
  rintro ⟨i,he⟩
  change ({c i,c (i+1)} : Finset V)={c u,c v} at he
  have hu : c u ∈ ({c i,c (i+1)} : Finset V) := he.symm ▸ (by simp)
  have hv : c v ∈ ({c i,c (i+1)} : Finset V) := he.symm ▸ (by simp)
  simp only [mem_insert,mem_singleton,hc.eq_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hne rfl
  · exact h1 rfl
  · exact h2 rfl
  · exact hne rfl

omit [Finite V] in
/-- Build an actual ordered rooted polygon from two actual disk charts
which meet only at the specified common third vertex. -/
theorem parent_disk_exists {l r : ℕ} (P : OrderedDisk V l) (Q : OrderedDisk V r)
    (hz : P.order 1=Q.order 0) (hI : P.disk⊓Q.disk=simplex {P.order 1}) :
    ∃ K : OrderedDisk V (l+r+2),
      K.disk=P.disk⊔Q.disk⊔simplex {P.order 0,Q.order 1,P.order 1} ∧
      K.order=parentOrder P.order Q.order ∧
      P.order=arcOrder K.order (r+3) (l+r+2+3) ∧
      Q.order=arcOrder K.order 1 (r+3) ∧
      K.disk.IsBoundaryRidge 2 {K.order 0,K.order 1} := by
  let x := P.order 0
  let y := Q.order 1
  let z := P.order 1
  let c := parentOrder P.order Q.order
  let K := P.disk⊔Q.disk⊔simplex {x,y,z}
  have hxy : x≠y := by
    intro he
    have hm : ({x} : Finset V) ∈ P.disk⊓Q.disk :=
      mem_inf.mpr ⟨orderedDisk_order_vertex P 0,he.symm ▸ orderedDisk_order_vertex Q 1⟩
    rw [hI,mem_simplex] at hm
    exact fin_ne_add_one (0:Fin (l+3)) (P.injective (mem_singleton.mp (singleton_subset_iff.mp hm.2)))
  have hxz : x≠z := fun he => fin_ne_add_one (0:Fin (l+3)) (P.injective he)
  have hyz : y≠z := fun he => fin_ne_add_one (0:Fin (r+3)) ((Q.injective (he.trans hz)).symm)
  have hAc : P.disk.IsBoundaryRidge 2 {x,z} := orderedDisk_boundary_edge P 0
  have hBc : Q.disk.IsBoundaryRidge 2 {y,z} := by
    have h := orderedDisk_boundary_edge Q 0
    change Q.disk.IsBoundaryRidge 2 {Q.order 1,P.order 1}
    rw [hz,pair_comm]
    exact h
  have hyA : ({y} : Finset V) ∉ P.disk := by
    intro hm
    have hh : ({y} : Finset V)∈P.disk⊓Q.disk :=
      mem_inf.mpr ⟨hm,orderedDisk_order_vertex Q 1⟩
    rw [hI,mem_simplex] at hh
    exact hyz (mem_singleton.mp (singleton_subset_iff.mp hh.2))
  have hxB : ({x} : Finset V) ∉ Q.disk := by
    intro hm
    have hh : ({x} : Finset V)∈P.disk⊓Q.disk :=
      mem_inf.mpr ⟨orderedDisk_order_vertex P 0,hm⟩
    rw [hI,mem_simplex] at hh
    exact hxz (mem_singleton.mp (singleton_subset_iff.mp hh.2))
  have hAF : P.disk⊓simplex {x,y,z}=simplex {x,z} := by
    apply SetLike.ext
    intro f
    rw [mem_inf,mem_simplex,mem_simplex]
    constructor
    · rintro ⟨hf,hne,hsub⟩
      refine ⟨hne,?_⟩
      intro u hu
      have hh := hsub hu
      simp only [mem_insert,mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hyA ((P.disk.isRelLowerSet_faces hf).2 (singleton_subset_iff.mpr hu) (by simp)))
      · exact Or.inr rfl
    · rintro ⟨hne,hsub⟩
      exact ⟨(P.disk.isRelLowerSet_faces (isRidge_iff.mp hAc.1).1).2 hsub hne,hne,hsub.trans (by simp [insert_subset])⟩
  have hBF : Q.disk⊓simplex {x,y,z}=simplex {y,z} := by
    apply SetLike.ext
    intro f
    rw [mem_inf,mem_simplex,mem_simplex]
    constructor
    · rintro ⟨hf,hne,hsub⟩
      refine ⟨hne,?_⟩
      intro u hu
      have hh := hsub hu
      simp only [mem_insert,mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl
      · exact False.elim (hxB ((Q.disk.isRelLowerSet_faces hf).2 (singleton_subset_iff.mpr hu) (by simp)))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨hne,hsub⟩
      exact ⟨(Q.disk.isRelLowerSet_faces (isRidge_iff.mp hBc.1).1).2 hsub hne,hne,hsub.trans (by simp)⟩
  have hK : K.IsCombinatorialBall 2 :=
    root_triangle_graft_ball P.isBall Q.isBall hxy hxz hyz hI hAF hBF hAc hBc
  have hci : Function.Injective c := parentOrder_injective P.injective Q.injective hz (by
    intro i j he
    have hm : ({P.order i}:Finset V) ∈ P.disk⊓Q.disk :=
      mem_inf.mpr ⟨orderedDisk_order_vertex P i,he.symm ▸ orderedDisk_order_vertex Q j⟩
    rw [hI,mem_simplex] at hm
    exact mem_singleton.mp (singleton_subset_iff.mp hm.2))
  have hP := parentOrder_arc_left P.order Q.order
  have hQ := parentOrder_arc_right P.order Q.order hz
  have hx : c 0=x := parentOrder_zero _ _
  have hy : c 1=y := parentOrder_one _ _
  have hzc : c (cycleIndex (l+r+2) (r+3))=z := parentOrder_third _ _
  have hBset := graft_root_boundary_set P.isBall Q.isBall hxy hxz hyz hI hAF hBF hAc hBc
  let Rg : Set (Finset V) := Set.range (fun i : Fin (l+r+2+3) => ({c i,c (i+1)}:Finset V))
  have haR : ({x,z}:Finset V)∉Rg := by
    rw [← hx,← hzc]
    apply pair_not_cycle_edge hci
    all_goals intro he; have hh := congrArg Fin.val he
    · rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      simp at hh
    · rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      simp at hh
    · rw [Fin.val_add_one,cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      have hne : cycleIndex (l+r+2) (r+3)≠Fin.last (l+r+2+2) := by
        intro h
        have he' := congrArg Fin.val h
        rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3),Fin.val_last] at he'
        omega
      rw [ite_eq_right hne] at hh
      simp at hh
  have hbR : ({y,z}:Finset V)∉Rg := by
    rw [← hy,← hzc]
    apply pair_not_cycle_edge hci
    all_goals intro he; have hh := congrArg Fin.val he
    · rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      simp at hh
    · rw [Fin.val_add_one,cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      have hone : (1:Fin (l+r+2+3)) ≠ Fin.last (l+r+2+2) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_last] at hv
      rw [ite_eq_right hone] at hh
      simp at hh
    · rw [Fin.val_add_one,cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
      have hne : cycleIndex (l+r+2) (r+3)≠Fin.last (l+r+2+2) := by
        intro h
        have he' := congrArg Fin.val h
        rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3),Fin.val_last] at he'
        omega
      rw [ite_eq_right hne] at hh
      simp at hh
  have hRg : Rg = diskEdge c '' {i : ℕ | i < l+r+2+3} := by
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i.val,i.isLt,?_⟩
      unfold diskEdge
      rw [cycleIndex_succ _ _ i.isLt]
      have he : cycleIndex (l+r+2) i.val=i := Fin.ext (cycleIndex_val_lt i.isLt)
      rw [he]
    · rintro ⟨i,hi,rfl⟩
      change i < l+r+2+3 at hi
      refine ⟨cycleIndex (l+r+2) i,?_⟩
      unfold diskEdge
      rw [cycleIndex_succ _ _ hi]
  have hAset : boundaryEdges P.disk = insert {x,z} (diskEdge c '' Set.Ico (r+3) (l+r+2+3)) := by
    rw [boundaryEdges_orderedDisk P,← hP]
    have hh := arcOrder_edge_range (p:=l) c (by omega : r+3 < l+r+2+3) (by omega : l+3=l+r+2+3-(r+3)+1)
    rw [hh,cycleIndex_wrap,hx,hzc,pair_comm]
  have hBset' : boundaryEdges Q.disk = insert {y,z} (diskEdge c '' Set.Ico 1 (r+3)) := by
    rw [boundaryEdges_orderedDisk Q,← hQ]
    have hh := arcOrder_edge_range (p:=r) c (by omega : 1 < r+3) (by omega : r+3=r+3-1+1)
    rw [hh,cycleIndex_one,hy,hzc]
  have heR : ∀ i, i < l+r+2+3 → diskEdge c i∈Rg := fun i hi => hRg.symm ▸ ⟨i,hi,rfl⟩
  have hAremove : boundaryEdges P.disk \ {{x,z}} = diskEdge c '' Set.Ico (r+3) (l+r+2+3) := by
    rw [hAset]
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
      exact haR (he ▸ heR i hi.2)
  have hBremove : boundaryEdges Q.disk \ {{y,z}} = diskEdge c '' Set.Ico 1 (r+3) := by
    rw [hBset']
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
      exact hbR (he ▸ heR i (lt_trans hi.2 (by omega)))
  have hKset : boundaryEdges K=Rg := by
    change boundaryEdges (P.disk⊔Q.disk⊔simplex {x,y,z})=Rg
    rw [hBset,hAremove,hBremove,hRg]
    ext e
    rw [Set.mem_union,Set.mem_union,Set.mem_singleton_iff]
    constructor
    · rintro ((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | rfl)
      · exact ⟨i,hi.2,rfl⟩
      · exact ⟨i,lt_trans hi.2 (by omega),rfl⟩
      · exact ⟨0,(show (0:ℕ)<l+r+2+3 by omega),by simp [diskEdge,cycleIndex_zero,cycleIndex_one,hx,hy]⟩
    · rintro ⟨i,hi,rfl⟩
      change i < l+r+2+3 at hi
      by_cases h0 : i=0
      · subst i
        exact Or.inr (by simp [diskEdge,cycleIndex_zero,cycleIndex_one,hx,hy])
      · left
        by_cases h : i < r+3
        · exact Or.inr ⟨i,⟨by omega,h⟩,rfl⟩
        · exact Or.inl ⟨i,⟨by omega,hi⟩,rfl⟩
  let de : OrderedDisk V (l+r+2) := ⟨K,hK,c,hci,by
    intro f
    rw [mem_pseudomanifoldBoundary_iff]
    constructor
    · rintro ⟨hne,r,hr,hsub⟩
      have hm : r∈boundaryEdges K := hr
      rw [hKset] at hm
      obtain ⟨i,rfl⟩ := hm
      exact ⟨hne,i,hsub⟩
    · rintro ⟨hne,i,hsub⟩
      have hm : ({c i,c (i+1)}:Finset V)∈Rg := ⟨i,rfl⟩
      exact ⟨hne,_,(show ({c i,c (i+1)}:Finset V) ∈ boundaryEdges K from hKset.symm ▸ hm),hsub⟩⟩
  exact ⟨de,rfl,rfl,hP.symm,hQ.symm,orderedDisk_boundary_edge de 0⟩

#print axioms parent_disk_exists
end RandomThresholds.PlanarEnumeration
