import RandomThresholds.PlanarEnumerationJoinCharts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem orderedDisk_order_vertex {m : ℕ} (D : OrderedDisk V m) (i : Fin (m+3)) :
    D.order i∈D.disk.vertices := vertices_mono (pseudomanifoldBoundary_le D.disk 2)
      ((orderedDisk_boundary_vertices D).symm ▸ ⟨i,rfl⟩)

omit [Finite V] in theorem complex_map_sup (A B : PC V) (p : Equiv.Perm V) :
    (A⊔B).map p = A.map p⊔B.map p := by
  apply SetLike.ext
  intro f
  rw [mem_map_iff,mem_sup,mem_map_iff,mem_map_iff]
  constructor
  · rintro ⟨s,hm,he⟩
    rcases mem_sup.mp hm with h | h
    · exact Or.inl ⟨s,h,he⟩
    · exact Or.inr ⟨s,h,he⟩
  · rintro (⟨s,h,he⟩ | ⟨s,h,he⟩)
    · exact ⟨s,mem_sup.mpr (Or.inl h),he⟩
    · exact ⟨s,mem_sup.mpr (Or.inr h),he⟩

/-- The ordered shape of the original disk is determined by its two
ordered residual polygon shapes and the boundary index of the root
triangle's third vertex. -/
theorem root_split_chart_injective {m l r : ℕ}
    (K L : OrderedDisk V m) (k : ℕ) (_hk : 1 < k) (hkn : k < m+3)
    (hlenA : l+3=m+4-k) (hlenB : r+3=k)
    (P R : OrderedDisk V l) (Q S : OrderedDisk V r)
    (hK : P.disk⊔Q.disk⊔simplex {K.order 0,K.order 1,K.order (cycleIndex m k)}=K.disk)
    (hL : R.disk⊔S.disk⊔simplex {L.order 0,L.order 1,L.order (cycleIndex m k)}=L.disk)
    (hI : P.disk⊓Q.disk=simplex {K.order (cycleIndex m k)})
    (hI' : R.disk⊓S.disk=simplex {L.order (cycleIndex m k)})
    (hP : P.order=arcOrder K.order k (m+3))
    (hR : R.order=arcOrder L.order k (m+3))
    (hQ : Q.order=arcOrder K.order 1 k)
    (hS : S.order=arcOrder L.order 1 k)
    (he : OrderedDisk.Rel P R) (hg : OrderedDisk.Rel Q S) :
    OrderedDisk.Rel K L := by
  obtain ⟨e,he,heO⟩ := he
  obtain ⟨g,hg,hgO⟩ := hg
  have hze : e (K.order (cycleIndex m k)) = L.order (cycleIndex m k) := by
    have hh := heO (1 : Fin (l+3))
    simpa [hP,hR,arcOrder] using hh
  have hzg : g (K.order (cycleIndex m k)) = L.order (cycleIndex m k) := by
    have hh := hgO (0 : Fin (r+3))
    simpa [hQ,hS,arcOrder] using hh
  obtain ⟨p,hpA,hpB,hpP,hpQ⟩ := merge_disk_charts hI hI' e g he hg hze hzg
  have horder : ∀ i : Fin (m+3), p (K.order i)=L.order i := by
    intro i
    by_cases hi : i=0
    · subst i
      have hh := heO (0 : Fin (l+3))
      have hK0 : P.order 0=K.order 0 := by simp [hP,arcOrder,cycleIndex_wrap]
      have hL0 : R.order 0=L.order 0 := by simp [hR,arcOrder,cycleIndex_wrap]
      rw [hK0,hL0] at hh
      have hm := orderedDisk_order_vertex P (0 : Fin (l+3))
      rw [hK0] at hm
      exact (hpP _ hm).trans hh
    · have hipos : 0 < i.val := by
        by_contra! hn
        apply hi
        apply Fin.ext
        have : i.val=0 := by omega
        simpa using this
      have hilt := i.isLt
      by_cases hik : i.val < k
      · let j : Fin (r+3) := ⟨i.val,by omega⟩
        have hj : j≠0 := by
          intro hh
          have h := congrArg Fin.val hh
          change i.val=0 at h
          omega
        have hidx : cycleIndex m (1+j.val-1)=i := by
          apply Fin.ext
          rw [cycleIndex_val_lt (by dsimp [j]; omega)]
          dsimp [j]; omega
        have hKj : Q.order j=K.order i := by rw [hQ,arcOrder,ite_eq_right hj,hidx]
        have hLj : S.order j=L.order i := by rw [hS,arcOrder,ite_eq_right hj,hidx]
        have hh := hgO j
        rw [hKj,hLj] at hh
        have hm := orderedDisk_order_vertex Q j
        rw [hKj] at hm
        exact (hpQ _ hm).trans hh
      · let j : Fin (l+3) := ⟨i.val-k+1,by omega⟩
        have hj : j≠0 := by
          intro hh
          have h := congrArg Fin.val hh
          change i.val-k+1=0 at h
          omega
        have hidx : cycleIndex m (k+j.val-1)=i := by
          apply Fin.ext
          rw [cycleIndex_val_lt (by dsimp [j]; omega)]
          dsimp [j]; omega
        have hKj : P.order j=K.order i := by rw [hP,arcOrder,ite_eq_right hj,hidx]
        have hLj : R.order j=L.order i := by rw [hR,arcOrder,ite_eq_right hj,hidx]
        have hh := heO j
        rw [hKj,hLj] at hh
        have hm := orderedDisk_order_vertex P j
        rw [hKj] at hm
        exact (hpP _ hm).trans hh
  refine ⟨p,?_,horder⟩
  rw [← hK,complex_map_sup,complex_map_sup,hpA,hpB,map_simplex]
  simp only [Finset.image_insert,Finset.image_singleton,horder]
  exact hL

#print axioms root_split_chart_injective
end RandomThresholds.PlanarEnumeration
