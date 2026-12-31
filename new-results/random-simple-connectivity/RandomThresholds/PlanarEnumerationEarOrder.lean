import RandomThresholds.PlanarEnumerationEarGraft
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

/-- Insert a new tip at boundary position 1. -/
def earOrder {m : ℕ} (c : Fin (m+3)→V) (y : V) : Fin (m+1+3)→V := fun i =>
  if hi : i.val=0 then c 0
  else if hj : i.val=1 then y
  else c ⟨i.val-1,by have := i.isLt; omega⟩

omit [Finite V] [LinearOrder V] in theorem earOrder_zero {m : ℕ} (c : Fin (m+3)→V) (y : V) :
    earOrder c y 0=c 0 := by simp [earOrder]

omit [Finite V] [LinearOrder V] in theorem earOrder_one {m : ℕ} (c : Fin (m+3)→V) (y : V) :
    earOrder c y 1=y := by simp [earOrder]

omit [Finite V] [LinearOrder V] in theorem earOrder_two {m : ℕ} (c : Fin (m+3)→V) (y : V) :
    earOrder c y 2=c 1 := by simp [earOrder,Nat.mod_eq_of_lt (by omega : 2<m+1+3)]

omit [Finite V] [LinearOrder V] in theorem earOrder_arc {m : ℕ} (c : Fin (m+3)→V) (y : V) :
    arcOrder (p:=m) (earOrder c y) 2 (m+1+3) = c := by
  funext i
  unfold arcOrder
  by_cases hi : i=0
  · rw [ite_eq_left hi,cycleIndex_wrap,earOrder_zero,hi]
  · rw [ite_eq_right hi]
    have hip : 0 < i.val := by
      by_contra! h
      apply hi
      apply Fin.ext
      have : i.val=0 := by omega
      simpa using this
    have hilt := i.isLt
    have hv : (cycleIndex (m+1) (2+i.val-1)).val = 2+i.val-1 :=
      cycleIndex_val_lt (by omega)
    have h0 : 2+i.val-1≠0 := by omega
    have h1 : 2+i.val-1≠1 := by omega
    simp only [earOrder,hv,dite_eq_right h0,dite_eq_right h1]
    congr 1
    apply Fin.ext
    dsimp
    omega

omit [Finite V] [LinearOrder V] in theorem earOrder_injective {m : ℕ}
    {c : Fin (m+3)→V} {y : V}
    (hc : Function.Injective c) (hy : ∀ i,y≠c i) :
    Function.Injective (earOrder c y) := by
  intro i j he
  have hi := i.isLt
  have hj := j.isLt
  unfold earOrder at he
  split_ifs at he with h0 h1 h2 h3
  all_goals try (apply Fin.ext; omega)
  · exact False.elim (hy 0 he.symm)
  · have h := congrArg (fun i : Fin (m+3) => i.val) (hc he)
    change 0=j.val-1 at h
    omega
  · exact False.elim (hy 0 he)
  · exact False.elim (hy _ he)
  · have h := congrArg (fun i : Fin (m+3) => i.val) (hc he)
    change i.val-1=0 at h
    omega
  · exact False.elim (hy _ he.symm)
  · have h := congrArg (fun i : Fin (m+3) => i.val) (hc he)
    change i.val-1=j.val-1 at h
    apply Fin.ext
    omega

theorem ear_ordered_graft {m : ℕ} (P : OrderedDisk V m) (y : V)
    (hy : y∉P.disk.vertices) :
    ∃ K : OrderedDisk V (m+1),
      K.disk=P.disk⊔simplex {P.order 0,y,P.order 1} ∧
      K.order=earOrder P.order y ∧
      P.order=arcOrder K.order 2 (m+1+3) ∧
      K.interiorCount=P.interiorCount := by
  let x := P.order 0
  let z := P.order 1
  let F := simplex ({x,y,z}:Finset V)
  let D := P.disk⊔F
  let c := earOrder P.order y
  have hxy : x≠y := fun h => hy (h ▸ orderedDisk_order_vertex P 0)
  have hyz : y≠z := fun h => hy (h.symm ▸ orderedDisk_order_vertex P 1)
  have hxz : x≠z := fun h => fin_ne_add_one (0:Fin (m+3)) (P.injective h)
  have hc : P.disk.IsBoundaryRidge 2 {x,z} := orderedDisk_boundary_edge P 0
  have hD := ear_graft_ball P.isBall hxy hxz hyz hy hc
  have hci : Function.Injective c := earOrder_injective P.injective (fun i he => hy (he.symm ▸ orderedDisk_order_vertex P i))
  have hP := earOrder_arc P.order y
  have hx : c 0=x := earOrder_zero _ _
  have hy' : c 1=y := earOrder_one _ _
  have hz : c 2=z := earOrder_two _ _
  let Rg : Set (Finset V) := Set.range (fun i : Fin (m+1+3) => ({c i,c (i+1)}:Finset V))
  have hR : ({x,z}:Finset V)∉Rg := by
    rw [← hx,← hz]
    apply pair_not_cycle_edge hci
    · intro h; have hh := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
    · intro h; have hh := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
    · intro h
      have hh := congrArg Fin.val h
      have hne : (2:Fin (m+1+3))≠Fin.last (m+1+2) := by
        intro h
        have he := congrArg Fin.val h
        simp [Fin.val_last,Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at he
      rw [Fin.val_add_one,ite_eq_right hne] at hh
      simp at hh
  have hPA : boundaryEdges P.disk = insert {x,z} (diskEdge c '' Set.Ico 2 (m+1+3)) := by
    rw [boundaryEdges_orderedDisk P,← hP,arcOrder_edge_range c (by omega : 2 < m+1+3) (by omega : m+3=m+1+3-2+1),
      cycleIndex_wrap,hx,pair_comm]
    have he : cycleIndex (m+1) 2=2 := Fin.ext (cycleIndex_val_lt (by omega))
    rw [he,hz]
  have heR : Rg = diskEdge c '' {i : ℕ | i < m+1+3} := by
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i.val,i.isLt,?_⟩
      unfold diskEdge
      rw [cycleIndex_succ _ _ i.isLt]
      have he : cycleIndex (m+1) i.val=i := Fin.ext (cycleIndex_val_lt i.isLt)
      rw [he]
    · rintro ⟨i,hi,rfl⟩
      change i < m+1+3 at hi
      refine ⟨cycleIndex (m+1) i,?_⟩
      unfold diskEdge
      rw [cycleIndex_succ _ _ hi]
  have hremove : boundaryEdges P.disk \ {{x,z}}=diskEdge c '' Set.Ico 2 (m+1+3) := by
    rw [hPA]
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
      apply hR
      rw [heR]
      exact ⟨i,hi.2,he⟩
  have hDset : boundaryEdges D=Rg := by
    change boundaryEdges (P.disk⊔simplex {x,y,z})=Rg
    rw [ear_graft_boundary_set P.isBall hxy hxz hyz hy hc,hremove,heR]
    ext e
    rw [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    have h0 : diskEdge c 0={x,y} := by simp [diskEdge,cycleIndex_zero,cycleIndex_one,hx,hy']
    have h1 : diskEdge c 1={y,z} := by
      have hh : cycleIndex (m+1) (1+1)=2 := Fin.ext (cycleIndex_val_lt (by omega))
      rw [diskEdge,cycleIndex_one,hh,hy',hz]
    constructor
    · rintro (⟨i,hi,rfl⟩ | (rfl|rfl))
      · exact ⟨i,hi.2,rfl⟩
      · exact ⟨0,(show (0:ℕ) < m+1+3 by omega),h0⟩
      · exact ⟨1,(show (1:ℕ) < m+1+3 by omega),h1⟩
    · rintro ⟨i,hi,rfl⟩
      change i < m+1+3 at hi
      by_cases hh : i=0
      · subst i; exact Or.inr (Or.inl h0)
      · by_cases hh : i=1
        · subst i; exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨i,⟨by omega,hi⟩,rfl⟩
  let K : OrderedDisk V (m+1) := ⟨D,hD,c,hci,by
    intro f
    rw [mem_pseudomanifoldBoundary_iff]
    constructor
    · rintro ⟨hne,r,hr,hsub⟩
      have hm : r∈boundaryEdges D := hr
      rw [hDset] at hm
      obtain ⟨i,rfl⟩ := hm
      exact ⟨hne,i,hsub⟩
    · rintro ⟨hne,i,hsub⟩
      have hm : ({c i,c (i+1)}:Finset V)∈Rg := ⟨i,rfl⟩
      exact ⟨hne,_,(show ({c i,c (i+1)}:Finset V)∈boundaryEdges D from hDset.symm ▸ hm),hsub⟩⟩
  refine ⟨K,rfl,rfl,hP.symm,?_⟩
  change D.vertices.ncard-(m+1+3)=P.disk.vertices.ncard-(m+3)
  have hv := ear_graft_vertex_budget hxy hxz hyz hy hc
  change D.vertices.ncard=P.disk.vertices.ncard+1 at hv
  omega

#print axioms ear_ordered_graft
end RandomThresholds.PlanarEnumeration
