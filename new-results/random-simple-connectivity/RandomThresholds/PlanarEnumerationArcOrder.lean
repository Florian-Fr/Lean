import RandomThresholds.PlanarEnumerationBoundaryCounts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

/-- The inherited cyclic order on an arc closed by its chord. The root
comes first, directed from the terminal vertex back to the start. -/
def arcOrder {m p : ℕ} (c : Fin (m+3) → V) (s t : ℕ) (i : Fin (p+3)) : V :=
  if i=0 then c (cycleIndex m t) else c (cycleIndex m (s+i.val-1))

omit [Finite V] [LinearOrder V] in theorem arcOrder_injective {m p s t : ℕ} {c : Fin (m+3) → V}
    (hc : Function.Injective c) (hs : 0 < s) (hst : s<t) (ht : t≤m+3)
    (hlen : p+3=t-s+1) : Function.Injective (arcOrder (p:=p) c s t) := by
  intro i j he
  unfold arcOrder at he
  split_ifs at he with hi hj hj
  · exact hi.trans hj.symm
  · have hjpos : 0 < j.val := by
      by_contra! hn
      apply hj
      apply Fin.ext
      have : j.val=0 := by omega
      simpa using this
    have hjlt := j.isLt
    have hslt : s+j.val-1 < m+3 := by omega
    have hh := congrArg Fin.val (hc he)
    rw [cycleIndex_val_lt hslt] at hh
    by_cases hwrap : t=m+3
    · rw [hwrap,cycleIndex_wrap] at hh
      simp at hh; omega
    · rw [cycleIndex_val_lt (by omega : t<m+3)] at hh
      omega
  · have hipos : 0 < i.val := by
      by_contra! hn
      apply hi
      apply Fin.ext
      have : i.val=0 := by omega
      simpa using this
    have hilt := i.isLt
    have hslt : s+i.val-1 < m+3 := by omega
    have hh := congrArg Fin.val (hc he)
    rw [cycleIndex_val_lt hslt] at hh
    by_cases hwrap : t=m+3
    · rw [hwrap,cycleIndex_wrap] at hh
      simp at hh; omega
    · rw [cycleIndex_val_lt (by omega : t<m+3)] at hh
      omega
  · have hipos : 0 < i.val := by
      by_contra! hn
      apply hi
      apply Fin.ext
      have : i.val=0 := by omega
      simpa using this
    have hjpos : 0 < j.val := by
      by_contra! hn
      apply hj
      apply Fin.ext
      have : j.val=0 := by omega
      simpa using this
    have hilt := i.isLt
    have hjlt := j.isLt
    have hh := congrArg Fin.val (hc he)
    rw [cycleIndex_val_lt (by omega : s+i.val-1 < m+3),
      cycleIndex_val_lt (by omega : s+j.val-1 < m+3)] at hh
    apply Fin.ext
    omega

omit [Finite V] in theorem arcOrder_zero_edge {m p s t : ℕ} (c : Fin (m+3) → V) :
    ({arcOrder (p:=p) c s t 0,arcOrder (p:=p) c s t (0+1)} : Finset V) =
      {c (cycleIndex m s),c (cycleIndex m t)} := by
  have hn : (0:Fin (p+3))+1≠0 := (fin_ne_add_one (0:Fin (p+3))).symm
  have hval : ((0:Fin (p+3))+1).val=1 := by simp
  simp [arcOrder,pair_comm]

omit [Finite V] in theorem arcOrder_old_edge {m p s t : ℕ} (c : Fin (m+3) → V)
    (hst : s<t) (hlen : p+3=t-s+1)
    (i : Fin (p+3)) (hi : i≠0) :
    ({arcOrder c s t i,arcOrder c s t (i+1)} : Finset V) =
      diskEdge c (s+i.val-1) := by
  have hipos : 0 < i.val := by
    by_contra! hn
    apply hi
    apply Fin.ext
    have : i.val=0 := by omega
    simpa using this
  have hs : s+i.val-1+1=s+i.val := by omega
  unfold arcOrder diskEdge
  rw [ite_eq_right hi,hs]
  by_cases hlast : i=Fin.last (p+2)
  · have h0 : i+1=0 := by rw [hlast]; exact Fin.last_add_one _
    rw [ite_eq_left h0]
    have hv := congrArg Fin.val hlast
    rw [Fin.val_last] at hv
    have he : s+i.val=t := by omega
    rw [he]
  · have hv : (i+1).val=i.val+1 := by rw [Fin.val_add_one,ite_eq_right hlast]
    have hne : i+1≠0 := by
      intro he
      have hh := congrArg Fin.val he
      rw [hv] at hh
      simp at hh
    rw [ite_eq_right hne,hv]
    have he : s+(i.val+1)-1=s+i.val := by omega
    rw [he]

omit [Finite V] in theorem arcOrder_edge_range {m p s t : ℕ} (c : Fin (m+3) → V)
    (hst : s<t) (hlen : p+3=t-s+1) :
    Set.range (fun i : Fin (p+3) => ({arcOrder c s t i,arcOrder c s t (i+1)} : Finset V)) =
      insert {c (cycleIndex m s),c (cycleIndex m t)} (diskEdge c '' Set.Ico s t) := by
  ext e
  rw [Set.mem_range,Set.mem_insert_iff]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i=0
    · subst i
      exact Or.inl (arcOrder_zero_edge c)
    · right
      have hipos : 0 < i.val := by
        by_contra! hn
        apply hi
        apply Fin.ext
        have : i.val=0 := by omega
        simpa using this
      have hilt := i.isLt
      exact ⟨s+i.val-1,⟨by omega,by omega⟩,(arcOrder_old_edge c hst hlen i hi).symm⟩
  · rintro (rfl | ⟨j,hj,rfl⟩)
    · exact ⟨0,arcOrder_zero_edge c⟩
    · have hjs : s≤j := hj.1
      have hjt : j<t := hj.2
      let i : Fin (p+3) := ⟨j-s+1,by omega⟩
      have hi : i≠0 := by
        intro hh
        have hv := congrArg Fin.val hh
        change j-s+1=0 at hv
        omega
      refine ⟨i,?_⟩
      rw [arcOrder_old_edge c hst hlen i hi]
      have he : s+i.val-1=j := by dsimp [i]; omega
      rw [he]

omit [Finite V] in
/-- Boundary edges determine the whole boundary; the inherited arc chart
therefore yields an actual rooted polygon, not merely matching counts. -/
theorem orderedDisk_from_arc {m p s t : ℕ}
    {c : Fin (m+3) → V} (hc : Function.Injective c)
    {D : PC V} (hD : D.IsCombinatorialBall 2)
    (hs : 0 < s) (hst : s<t) (ht : t≤m+3) (hlen : p+3=t-s+1)
    (he : boundaryEdges D = insert {c (cycleIndex m s),c (cycleIndex m t)}
      (diskEdge c '' Set.Ico s t)) :
    ∃ P : OrderedDisk V p, P.disk=D ∧ P.order=arcOrder c s t := by
  let o : Fin (p+3)→V := arcOrder c s t
  have hi := arcOrder_injective (p:=p) hc hs hst ht hlen
  refine ⟨⟨D,hD,o,hi,?_⟩,rfl,rfl⟩
  have he' : boundaryEdges D = Set.range (fun i : Fin (p+3) => ({o i,o (i+1)} : Finset V)) :=
    he.trans (arcOrder_edge_range c hst hlen).symm
  intro f
  rw [mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hne,r,hr,hsub⟩
    have hr' : r ∈ boundaryEdges D := hr
    rw [he'] at hr'
    obtain ⟨i,rfl⟩ := hr'
    exact ⟨hne,i,hsub⟩
  · rintro ⟨hne,i,hsub⟩
    refine ⟨hne,{o i,o (i+1)},?_ ,hsub⟩
    have hh : ({o i,o (i+1)} : Finset V) ∈ boundaryEdges D :=
      he'.symm ▸ ⟨i,rfl⟩
    exact hh

#print axioms orderedDisk_from_arc
end RandomThresholds.PlanarEnumeration
