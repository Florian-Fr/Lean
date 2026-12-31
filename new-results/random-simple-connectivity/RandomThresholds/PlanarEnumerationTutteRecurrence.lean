import RandomThresholds.PlanarEnumerationTriangleBase
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- Coefficient convolution of ordered disk catalogues. -/
noncomputable def diskConv (V : Type) [LinearOrder V] [Finite V] (l r n : ℕ) : ℕ :=
  ∑ i : Fin (n+1), rootedDiskCount V l i.val * rootedDiskCount V r (n-i.val)

/-- Number of actual disks whose root triangle has third vertex in the
boundary, i.e. the ear and two-chord branches of the Tutte recursion. -/
noncomputable def boundaryRootCount (V : Type) [LinearOrder V] [Finite V] (m n : ℕ) : ℕ :=
  ∑ i : Fin (m+3), Nat.card (RootPositionClass V m n (some i))

theorem boundaryRootCount_triangle {n : ℕ} (hsize : 3 ≤ Nat.card V) :
    boundaryRootCount V 0 n = if n=0 then 1 else 0 := by
  unfold boundaryRootCount
  rw [Fin.sum_univ_three,rootPosition_zero_card,rootPosition_one_card]
  by_cases hn : n=0
  · subst n
    rw [triangular_position_count_one hsize]; simp
  · rw [triangular_position_count_zero hn]; simp [hn]

theorem boundaryRootCount_quad {n : ℕ} (hsize : n+5 ≤ Nat.card V) :
    boundaryRootCount V 1 n = 2*rootedDiskCount V 0 n := by
  unfold boundaryRootCount
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
  change Nat.card (RootPositionClass V 1 n (some 0))+
    (Nat.card (RootPositionClass V 1 n (some 1))+
    (Nat.card (RootPositionClass V 1 n (some 2))+Nat.card (RootPositionClass V 1 n (some (Fin.last 3)))))=_
  rw [rootPosition_zero_card,rootPosition_one_card,ear_position_card hsize,left_ear_position_card hsize]
  omega

theorem proper_fiber_count {m n k : ℕ} (hk : 3≤k) (hkm : k<m+2)
    (hsize : n+m+4 ≤ Nat.card V) :
    Nat.card (RootPositionClass V m n (some (cycleIndex m k))) =
      diskConv V (m+1-k) (k-3) n := by
  have he : (m+1-k)+(k-3)+2=m := by omega
  let l := m+1-k
  let r := k-3
  have hk' : k=r+3 := by dsimp [r]; omega
  have hs : n+l+r+6 ≤ Nat.card V := by dsimp [l,r]; omega
  rw [hk']
  have h := two_chord_position_card (V:=V) (l:=l) (r:=r) (n:=n) hs
  change l+r+2=m at he
  unfold diskConv
  rw [← hk']
  rw [he,← hk'] at h
  exact h

theorem boundaryRootCount_large {m n : ℕ} (hsize : n+m+6 ≤ Nat.card V) :
    boundaryRootCount V (m+2) n = 2*rootedDiskCount V (m+1) n +
      ∑ i : Fin (m+1), diskConv V (m-i.val) i.val n := by
  unfold boundaryRootCount
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  rw [show (0:Fin (m+2+3))=0 from rfl]
  have h0 : Nat.card (RootPositionClass V (m+2) n (some 0))=0 := rootPosition_zero_card _ _
  have h1 : Nat.card (RootPositionClass V (m+2) n (some 1))=0 := rootPosition_one_card _ _
  have h2 : Nat.card (RootPositionClass V (m+2) n (some 2))=rootedDiskCount V (m+1) n :=
    ear_position_card (by omega)
  have hlast : Nat.card (RootPositionClass V (m+2) n (some (Fin.last (m+4))))=rootedDiskCount V (m+1) n :=
    left_ear_position_card (by omega)
  have hsum : (∑ i : Fin (m+1), Nat.card (RootPositionClass V (m+2) n (some i.castSucc.succ.succ.succ))) =
      ∑ i : Fin (m+1), diskConv V (m-i.val) i.val n := by
    apply Finset.sum_congr rfl
    intro i _
    have he : i.castSucc.succ.succ.succ = cycleIndex (m+2) (i.val+3) := by
      apply Fin.ext
      rw [cycleIndex_val_lt (by have := i.isLt; omega)]
      rfl
    rw [he,proper_fiber_count (by omega) (by have := i.isLt; omega) (by omega)]
    congr 1; omega
  change Nat.card (RootPositionClass V (m+2) n (some 0))+
    (Nat.card (RootPositionClass V (m+2) n (some 1))+
    (Nat.card (RootPositionClass V (m+2) n (some 2))+
    ((∑ i : Fin (m+1), Nat.card (RootPositionClass V (m+2) n (some i.castSucc.succ.succ.succ)))+
     Nat.card (RootPositionClass V (m+2) n (some (Fin.last (m+4)))))))=_
  rw [h0,h1,h2,hlast,hsum]
  omega

theorem rootedDisk_zero_interior (m : ℕ) :
    rootedDiskCount V m 0=boundaryRootCount V m 0 := by
  rw [rootPosition_card,Fintype.sum_option,rootPosition_none_zero_card,zero_add]
  rfl

/-- Full ordinary simple triangulation coefficient recurrence, with
the negative convolution moved to the left for natural coefficients. -/
theorem rootedDisk_tutte_recursion {m n : ℕ} (hsize : n+m+6 ≤ Nat.card V) :
    rootedDiskCount V m (n+1)+diskConv V 0 m n =
      rootedDiskCount V (m+1) n + boundaryRootCount V m (n+1) := by
  rw [rootPosition_card (V:=V) m (n+1),Fintype.sum_option]
  change Nat.card (RootPositionClass V m (n+1) none)+boundaryRootCount V m (n+1)+diskConv V 0 m n=_
  have h := interior_position_add_correction (V:=V) (m:=m) (n:=n) (by omega)
  change Nat.card (RootPositionClass V m (n+1) none)+diskConv V 0 m n = rootedDiskCount V (m+1) n at h
  omega

#print axioms rootedDisk_tutte_recursion
#print axioms boundaryRootCount_large
#print axioms rootedDisk_zero_interior
end RandomThresholds.PlanarEnumeration
