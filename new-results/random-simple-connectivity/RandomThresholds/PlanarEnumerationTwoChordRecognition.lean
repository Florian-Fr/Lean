import RandomThresholds.PlanarEnumerationTriangleChordCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

theorem two_chord_recognition {l r n : ℕ} (K : OrderedDisk V (l+r+2))
    (ha : ∃ a : V, ({a}:Finset V)∉K.disk) (hcount : K.interiorCount=n) :
    ({K.order 0,K.order 1,K.order (cycleIndex (l+r+2) (r+3))}:Finset V)∈K.disk ↔
    ∃ P : OrderedDisk V l, ∃ Q : OrderedDisk V r, TwoChordData K P Q ∧ P.interiorCount+Q.interiorCount=n := by
  let k := r+3
  let j := cycleIndex (l+r+2) k
  let x := K.order 0
  let y := K.order 1
  let z := K.order j
  have hj : j.val=k := cycleIndex_val_lt (by dsimp [k]; omega)
  have hxy : x≠y := fun h => fin_ne_add_one (0:Fin (l+r+2+3)) (K.injective h)
  have hxz : x≠z := by
    intro h
    have hh := congrArg Fin.val (K.injective h)
    change (0:Fin (l+r+2+3)).val=j.val at hh
    rw [hj] at hh
    simp [k] at hh
  have hyz : y≠z := by
    intro h
    have hh := congrArg Fin.val (K.injective h)
    change (1:Fin (l+r+2+3)).val=j.val at hh
    rw [hj] at hh
    simp [k] at hh
  have hnot0 : ¬ K.disk.IsBoundaryRidge 2 {x,z} := by
    change ({x,z}:Finset V)∉boundaryEdges K.disk
    rw [boundaryEdges_orderedDisk]
    apply pair_not_cycle_edge K.injective
    all_goals intro h; have hh := congrArg Fin.val h
    · change (0:Fin (l+r+2+3)).val=j.val at hh
      rw [hj] at hh; simp [k] at hh
    · change (1:Fin (l+r+2+3)).val=j.val at hh
      rw [hj] at hh; simp [k] at hh
    · have hlast : j≠Fin.last (l+r+2+2) := by
        intro h
        have h' := congrArg Fin.val h
        rw [hj,Fin.val_last] at h'; dsimp [k] at h'; omega
      rw [Fin.val_add_one,ite_eq_right hlast,hj] at hh
      simp [k] at hh
  have hnot1 : ¬ K.disk.IsBoundaryRidge 2 {y,z} := by
    change ({y,z}:Finset V)∉boundaryEdges K.disk
    rw [boundaryEdges_orderedDisk]
    apply pair_not_cycle_edge K.injective
    all_goals intro h; have hh := congrArg Fin.val h
    · change (1:Fin (l+r+2+3)).val=j.val at hh
      rw [hj] at hh; simp [k] at hh
    · change (2:Fin (l+r+2+3)).val=j.val at hh
      have h2 : (2:Fin (l+r+2+3)).val=2 := by change 2%(l+r+2+3)=2; exact Nat.mod_eq_of_lt (by omega)
      rw [h2,hj] at hh
      dsimp [k] at hh; omega
    · have hlast : j≠Fin.last (l+r+2+2) := by
        intro h
        have h' := congrArg Fin.val h
        rw [hj,Fin.val_last] at h'; dsimp [k] at h'; omega
      rw [Fin.val_add_one,ite_eq_right hlast,hj] at hh
      simp [k] at hh
  constructor
  · intro hf
    obtain ⟨a,ha⟩ := ha
    have hz : ({z}:Finset V)∈K.disk.pseudomanifoldBoundary 2 := by
      rw [K.boundary]; exact ⟨by simp,j,by simp [z]⟩
    obtain ⟨A,B,hA,hB,hU,hI,hAF,hBF,hAc,hBc⟩ :=
      root_triangle_two_chords K.isBall ha hxy hxz hyz hf (orderedDisk_boundary_edge K 0) hz hnot0 hnot1
    obtain ⟨hAS,hBS⟩ := root_split_boundary_sets K k (by dsimp [k]; omega)
      (by dsimp [k]; omega) hA hB hU hI hAF hBF hAc hBc hnot0 hnot1
    obtain ⟨P,hP,hPO⟩ := orderedDisk_from_arc (p:=l) K.injective hA
      (by dsimp [k]; omega : 0<k) (by dsimp [k]; omega : k<l+r+2+3)
      (by omega : l+r+2+3≤l+r+2+3) (by dsimp [k]; omega : l+3=l+r+2+3-k+1) (by rw [cycleIndex_wrap,pair_comm]; exact hAS)
    obtain ⟨Q,hQ,hQO⟩ := orderedDisk_from_arc (p:=r) K.injective hB
      (by omega : 0<1) (by dsimp [k]; omega : 1<k)
      (by omega : k≤l+r+2+3) (by omega : r+3=k-1+1) (by rw [cycleIndex_one]; exact hBS)
    have hV := root_split_vertex_budget hU hI hAc hBc
    have hleP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
    have hleQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q.disk 2))
    have hleK := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
    rw [orderedDisk_boundary_card P,hP] at hleP
    rw [orderedDisk_boundary_card Q,hQ] at hleQ
    rw [orderedDisk_boundary_card K] at hleK
    refine ⟨P,Q,⟨?_,?_,?_,?_,hPO,hQO⟩,?_⟩
    · rw [hP,hQ]; exact hU
    · rw [hP,hQ]; exact hI
    · rw [hP]; exact hAF
    · rw [hQ]; exact hBF
    · unfold OrderedDisk.interiorCount at hcount ⊢
      rw [hP,hQ]
      omega
  · rintro ⟨P,Q,h,_⟩
    rw [← h.union]
    exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))

theorem triangleChord_convolution {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (TriangleChordClass V m n)=
      ∑ i : Fin (n+1), rootedDiskCount V 0 i.val * rootedDiskCount V m (n-i.val) := by
  rw [triangleChord_card hsize,Nat.card_congr (pairSizeEquiv (V:=V) 0 m n),Nat.card_sigma]
  simp only [Nat.card_prod,rootedDiskCount]

#print axioms two_chord_recognition
#print axioms triangleChord_convolution
end RandomThresholds.PlanarEnumeration
