import RandomThresholds.PlanarEnumerationRootPartition
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

theorem interior_position_iff {m n : ℕ} (q : RootedDiskClass V m)
    (hsize : n+m+5 ≤ Nat.card V) :
    (diskClassInterior q=n+1 ∧ diskClassPosition q=none) ↔
      ∃ (K : OrderedDisk V m) (E : OrderedDisk V (m+1)), q=diskShape K ∧ InteriorData K E ∧ E.interiorCount=n := by
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    change K.interiorCount=n+1 at hc
    rw [diskShape_rootPosition,rootPosition_none_recognize] at hp
    obtain ⟨E,hE,hcE⟩ := (rooted_interior_recognition K hc hsize).mp hp
    exact ⟨K,E,hK.symm,hE,hcE⟩
  · rintro ⟨K,E,rfl,hE,hc⟩
    have hn := hE.count
    rw [hc] at hn
    refine ⟨hn.symm,?_⟩
    rw [diskShape_rootPosition,rootPosition_none_recognize]
    exact ⟨E.order 1,by rw [hE.union]; exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩)),hE.interior⟩

theorem interior_position_card {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (RootPositionClass V m (n+1) none)=Nat.card (InteriorParentClass V m n) :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun q => interior_position_iff q hsize))

theorem ear_position_iff {m n : ℕ} (q : RootedDiskClass V (m+1))
    (hsize : n+m+5 ≤ Nat.card V) :
    (diskClassInterior q=n ∧ diskClassPosition q=some 2) ↔
      ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m), q=diskShape K ∧ EarData K P ∧ P.interiorCount=n := by
  have hn0 : (2:Fin (m+1+3))≠0 := by
    intro h
    have hh := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
  have hn1 : (2:Fin (m+1+3))≠1 := by
    intro h
    have hh := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    change K.interiorCount=n at hc
    rw [diskShape_rootPosition,rootPosition_some_recognize K 2 hn0 hn1] at hp
    obtain ⟨P,hP,hcP⟩ := (rooted_ear_recognition K hc hsize).mp hp
    exact ⟨K,P,hK.symm,hP,hcP⟩
  · rintro ⟨K,P,rfl,hP,hc⟩
    refine ⟨hP.count.trans hc,?_⟩
    rw [diskShape_rootPosition,rootPosition_some_recognize K 2 hn0 hn1,hP.union]
    exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))

theorem ear_position_card {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (RootPositionClass V (m+1) n (some 2))=rootedDiskCount V m n := by
  calc
    _ = Nat.card (EarParentClass V m n) := Nat.card_congr (Equiv.subtypeEquivRight (fun q => ear_position_iff q hsize))
    _ = _ := ear_parent_card (by omega)

theorem left_ear_position_iff {m n : ℕ} (q : RootedDiskClass V (m+1))
    (hsize : n+m+5 ≤ Nat.card V) :
    (diskClassInterior q=n ∧ diskClassPosition q=some (Fin.last (m+3))) ↔
      ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m), reverseDiskClass q=diskShape K ∧ EarData K P ∧ P.interiorCount=n := by
  have hn0 : Fin.last (m+3)≠0 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  have hn1 : Fin.last (m+3)≠1 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    change K.interiorCount=n at hc
    rw [diskShape_rootPosition,rootPosition_some_recognize K _ hn0 hn1] at hp
    obtain ⟨P,hP,hcP⟩ := (rooted_left_ear_recognition K hc hsize).mp hp
    exact ⟨K.reverse,P,by rw [← hK]; rfl,hP,hcP⟩
  · rintro ⟨K,P,hK,hP,hc⟩
    have hq := congrArg reverseDiskClass hK
    rw [reverseDiskClass_involution] at hq
    change q=diskShape K.reverse at hq
    rw [hq]
    have hcc : K.interiorCount=n := hP.count.trans hc
    have hrev : K.reverse.interiorCount=n := hcc
    refine ⟨hrev,?_⟩
    rw [diskShape_rootPosition,rootPosition_some_recognize K.reverse _ hn0 hn1]
    apply (rooted_left_ear_recognition K.reverse hrev hsize).mpr
    rw [OrderedDisk.reverse_reverse]
    exact ⟨P,hP,hc⟩

theorem left_ear_position_card {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (RootPositionClass V (m+1) n (some (Fin.last (m+3))))=rootedDiskCount V m n := by
  calc
    _ = Nat.card (LeftEarParentClass V m n) := Nat.card_congr (Equiv.subtypeEquivRight (fun q => left_ear_position_iff q hsize))
    _ = _ := left_ear_parent_card (by omega)

theorem two_chord_position_iff {l r n : ℕ} (q : RootedDiskClass V (l+r+2))
    (hsize : n+l+r+6 ≤ Nat.card V) :
    (diskClassInterior q=n ∧ diskClassPosition q=some (cycleIndex (l+r+2) (r+3))) ↔
      ∃ (K : OrderedDisk V (l+r+2)) (P : OrderedDisk V l) (Q : OrderedDisk V r),
        q=diskShape K ∧ TwoChordData K P Q ∧ P.interiorCount+Q.interiorCount=n := by
  let j := cycleIndex (l+r+2) (r+3)
  have hj : j.val=r+3 := cycleIndex_val_lt (by omega)
  have hn0 : j≠0 := by intro h; have hh := congrArg Fin.val h; rw [hj] at hh; simp at hh
  have hn1 : j≠1 := by intro h; have hh := congrArg Fin.val h; rw [hj] at hh; simp at hh
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    change K.interiorCount=n at hc
    rw [diskShape_rootPosition,rootPosition_some_recognize K _ hn0 hn1] at hp
    obtain ⟨P,Q,hPQ,hcPQ⟩ := (two_chord_recognition K (rootedDisk_exists_spare K hc (by omega)) hc).mp hp
    exact ⟨K,P,Q,hK.symm,hPQ,hcPQ⟩
  · rintro ⟨K,P,Q,rfl,hPQ,hc⟩
    have hf : ({K.order 0,K.order 1,K.order j}:Finset V)∈K.disk := by
      rw [← hPQ.union]
      exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))
    -- The interior count follows directly from the face union and common vertex.
    have hx : K.order 0=P.order 0 := by rw [hPQ.leftOrder,arcOrder]; simp [cycleIndex_wrap]
    have hz : K.order j=P.order 1 := by rw [hPQ.leftOrder,arcOrder]; simp [j]
    have hy : K.order 1=Q.order 1 := by
      rw [hPQ.rightOrder,arcOrder]
      simp [cycleIndex_one]
    have hAc : P.disk.IsBoundaryRidge 2 {K.order 0,K.order j} := by rw [hx,hz]; exact orderedDisk_boundary_edge P 0
    have hBc : Q.disk.IsBoundaryRidge 2 {K.order 1,K.order j} := by
      have hz' : K.order j=Q.order 0 := by rw [hPQ.rightOrder,arcOrder]; simp [j]
      rw [hy,hz',pair_comm]; exact orderedDisk_boundary_edge Q 0
    have hv := root_split_vertex_budget hPQ.union hPQ.meet hAc hBc
    have hP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
    have hQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q.disk 2))
    have hK := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
    rw [orderedDisk_boundary_card P] at hP
    rw [orderedDisk_boundary_card Q] at hQ
    rw [orderedDisk_boundary_card K] at hK
    refine ⟨?_,?_⟩
    · change K.interiorCount=n
      unfold OrderedDisk.interiorCount at hc ⊢
      omega
    · rw [diskShape_rootPosition,rootPosition_some_recognize K j hn0 hn1]
      exact hf

theorem two_chord_position_card {l r n : ℕ} (hsize : n+l+r+6 ≤ Nat.card V) :
    Nat.card (RootPositionClass V (l+r+2) n (some (cycleIndex (l+r+2) (r+3)))) =
      ∑ i : Fin (n+1), rootedDiskCount V l i.val * rootedDiskCount V r (n-i.val) := by
  calc
    _ = Nat.card (TwoChordParentClass V l r n) := Nat.card_congr (Equiv.subtypeEquivRight (fun q => two_chord_position_iff q hsize))
    _ = _ := twoChord_convolution (by omega)

#print axioms interior_position_card
#print axioms ear_position_card
#print axioms left_ear_position_card
#print axioms two_chord_position_card
end RandomThresholds.PlanarEnumeration
