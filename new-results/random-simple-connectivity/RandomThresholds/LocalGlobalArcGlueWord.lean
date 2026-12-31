import RandomThresholds.LocalGlobalArcGlueIncidence
import Mathlib.Order.Interval.Finset.Fin

/-! Concatenate the two complementary boundary arcs after identifying
their common initial arc; the second complementary arc is traversed
in reverse. The outer cyclic word has exactly the expected perimeter. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace ArcGlue
variable {b c k : ℕ} {D : DiskDomain b} {E : DiskDomain c} {V : Type*}
  [DecidableEq V] (G : ArcGlue D E V k)

abbrev leftLength : ℕ := b+3-k
abbrev rightLength : ℕ := c+3-k
abbrev outLength : ℕ := leftLength (b:=b) (k:=k)+rightLength (c:=c) (k:=k)
abbrev outB : ℕ := outLength (b:=b) (c:=c) (k:=k)-3

omit [DecidableEq V] in
theorem outB_length (G : ArcGlue D E V k) (hpatch : k+2≤c+3) : outB (b:=b) (c:=c) (k:=k)+3=outLength (b:=b) (c:=c) (k:=k) := by
  have := G.kD
  unfold outB outLength leftLength rightLength
  omega

def outerWord (hpatch : k+2≤c+3) (i : Fin (outB (b:=b) (c:=c) (k:=k)+3)) : V :=
  if h : i.val<leftLength (b:=b) (k:=k) then
    G.left (D.boundaryVertex ⟨k+i.val,by have := G.kD; unfold leftLength at h; omega⟩)
  else if h' : i.val=leftLength (b:=b) (k:=k) then G.right (E.boundaryVertex 0)
  else
    G.right (E.boundaryVertex ⟨c+3-(i.val-leftLength (b:=b) (k:=k)),by
      have hi : i.val<outLength (b:=b) (c:=c) (k:=k) := i.isLt.trans_le (G.outB_length hpatch).le
      simp only [outLength,leftLength,rightLength] at h h' hi ⊢
      have := G.kE
      omega⟩)

omit [DecidableEq V] in
theorem outerWord_left (hpatch : k+2≤c+3) (i : Fin (outB (b:=b) (c:=c) (k:=k)+3))
    (hi : i.val<leftLength (b:=b) (k:=k)) :
    G.outerWord hpatch i=G.left (D.boundaryVertex ⟨k+i.val,by have := G.kD; unfold leftLength at hi; omega⟩) := by
  simp [outerWord,hi]

omit [DecidableEq V] in
theorem outerWord_joint (hpatch : k+2≤c+3) (i : Fin (outB (b:=b) (c:=c) (k:=k)+3))
    (hi : i.val=leftLength (b:=b) (k:=k)) :
    G.outerWord hpatch i=G.right (E.boundaryVertex 0) := by
  simp [outerWord,hi]

omit [DecidableEq V] in
theorem outerWord_right (hpatch : k+2≤c+3) (i : Fin (outB (b:=b) (c:=c) (k:=k)+3))
    (hi : leftLength (b:=b) (k:=k) < i.val) :
    G.outerWord hpatch i=G.right (E.boundaryVertex ⟨c+3-(i.val-leftLength (b:=b) (k:=k)),by
      have hj : i.val<outLength (b:=b) (c:=c) (k:=k) := i.isLt.trans_le (G.outB_length hpatch).le
      simp only [outLength,leftLength,rightLength] at hi hj ⊢
      have := G.kE
      omega⟩) := by
  simp [outerWord,not_lt_of_ge hi.le,hi.ne']

omit [DecidableEq V] in
theorem joint_label : G.right (E.boundaryVertex 0)=G.left (D.boundaryVertex 0) :=
  (G.common_label ⟨0,by omega⟩).symm

omit [DecidableEq V] in
theorem start_label : G.left (D.boundaryVertex ⟨k,G.kD⟩)=G.right (E.boundaryVertex ⟨k,G.kE⟩) :=
  G.common_label ⟨k,by omega⟩

omit [DecidableEq V] in
theorem outerWord_injective (hpatch : k+2≤c+3) : Function.Injective (G.outerWord hpatch) := by
  intro i j h
  have hi : i.val<outLength (b:=b) (c:=c) (k:=k) := i.isLt.trans_le (G.outB_length hpatch).le
  have hj : j.val<outLength (b:=b) (c:=c) (k:=k) := j.isLt.trans_le (G.outB_length hpatch).le
  have hD := G.kD
  have hE := G.kE
  have hk := G.positive
  rcases lt_trichotomy i.val (leftLength (b:=b) (k:=k)) with hx|hx|hx <;>
    rcases lt_trichotomy j.val (leftLength (b:=b) (k:=k)) with hy|hy|hy
  · rw [G.outerWord_left hpatch i hx,G.outerWord_left hpatch j hy] at h
    have he := congrArg Fin.val (D.boundary_inj (G.left.injective h))
    change k+i.val=k+j.val at he
    exact Fin.ext (by omega)
  · rw [G.outerWord_left hpatch i hx,G.outerWord_joint hpatch j hy] at h
    obtain ⟨a,ha,hb⟩ := (G.common_vertex _ _).mp h
    have he := congrArg Fin.val (D.boundary_inj ha)
    have he' := congrArg Fin.val (E.boundary_inj hb)
    change k+i.val=a.val at he
    change 0=a.val at he'
    omega
  · rw [G.outerWord_left hpatch i hx,G.outerWord_right hpatch j hy] at h
    obtain ⟨a,ha,hb⟩ := (G.common_vertex _ _).mp h
    have he := congrArg Fin.val (E.boundary_inj hb)
    change c+3-(j.val-leftLength (b:=b) (k:=k))=a.val at he
    simp only [outLength,leftLength,rightLength] at hi hj hx hy he
    omega
  · rw [G.outerWord_joint hpatch i hx,G.outerWord_left hpatch j hy] at h
    obtain ⟨a,ha,hb⟩ := (G.common_vertex _ _).mp h.symm
    have he := congrArg Fin.val (D.boundary_inj ha)
    have he' := congrArg Fin.val (E.boundary_inj hb)
    change k+j.val=a.val at he
    change 0=a.val at he'
    omega
  · exact Fin.ext (hx.trans hy.symm)
  · rw [G.outerWord_joint hpatch i hx,G.outerWord_right hpatch j hy] at h
    have he := congrArg Fin.val (E.boundary_inj (G.right.injective h))
    change 0=c+3-(j.val-leftLength (b:=b) (k:=k)) at he
    simp only [outLength,leftLength,rightLength] at hi hj hx hy he
    omega
  · rw [G.outerWord_right hpatch i hx,G.outerWord_left hpatch j hy] at h
    obtain ⟨a,ha,hb⟩ := (G.common_vertex _ _).mp h.symm
    have he := congrArg Fin.val (E.boundary_inj hb)
    change c+3-(i.val-leftLength (b:=b) (k:=k))=a.val at he
    simp only [outLength,leftLength,rightLength] at hi hj hx hy he
    omega
  · rw [G.outerWord_right hpatch i hx,G.outerWord_joint hpatch j hy] at h
    have he := congrArg Fin.val (E.boundary_inj (G.right.injective h))
    change c+3-(i.val-leftLength (b:=b) (k:=k))=0 at he
    simp only [outLength,leftLength,rightLength] at hi hj hx hy he
    omega
  · rw [G.outerWord_right hpatch i hx,G.outerWord_right hpatch j hy] at h
    have he := congrArg Fin.val (E.boundary_inj (G.right.injective h))
    change c+3-(i.val-leftLength (b:=b) (k:=k))=c+3-(j.val-leftLength (b:=b) (k:=k)) at he
    simp only [outLength,leftLength,rightLength] at hi hj hx hy he
    exact Fin.ext (by omega)

omit [DecidableEq V] in
theorem outNext_val (G : ArcGlue D E V k) (hpatch : k+2≤c+3) (i : Fin (outB (b:=b) (c:=c) (k:=k)+3)) :
    (i+1).val = if i.val+1=outLength (b:=b) (c:=c) (k:=k) then 0 else i.val+1 := by
  rw [Fin.val_add_one]
  by_cases h : i=Fin.last (outB (b:=b) (c:=c) (k:=k)+2)
  · have he : i.val+1=outLength (b:=b) (c:=c) (k:=k) := by rw [h,Fin.val_last]; exact G.outB_length hpatch
    rw [ite_eq_left h,ite_eq_left he]
  · have he : i.val+1≠outLength (b:=b) (c:=c) (k:=k) := fun hh => h (Fin.ext (by
      rw [Fin.val_last]
      have he' := G.outB_length hpatch
      omega))
    rw [ite_eq_right h,ite_eq_right he]

theorem left_boundary_word_edge (hpatch : k+2≤c+3) (i : Fin (b+3)) (hi : k ≤ i.val) :
    ∃ j : Fin (outB (b:=b) (c:=c) (k:=k)+3), (D.rim i).image G.left =
      {G.outerWord hpatch j,G.outerWord hpatch (j+1)} := by
  have hD := G.kD
  have hE := G.kE
  have hlen := G.outB_length hpatch
  let j : Fin (outB (b:=b) (c:=c) (k:=k)+3) := ⟨i.val-k,by
    rw [hlen]
    unfold outLength leftLength rightLength
    omega⟩
  have hj : j.val<leftLength (b:=b) (k:=k) := by
    dsimp [j,leftLength]
    omega
  have hj' : (j+1).val=j.val+1 := by
    rw [G.outNext_val hpatch,ite_eq_right]
    simp only [outLength,leftLength,rightLength] at hj ⊢
    omega
  have hlabel : G.outerWord hpatch j=G.left (D.boundaryVertex i) := by
    rw [G.outerWord_left hpatch j hj]
    congr 2
    apply Fin.ext
    dsimp [j]
    omega
  refine ⟨j,?_⟩
  rw [hlabel,DiskDomain.rim,image_insert,image_singleton]
  by_cases hlast : i=Fin.last (b+2)
  · have hnext : (j+1).val=leftLength (b:=b) (k:=k) := by
      rw [hj']
      dsimp [j,leftLength]
      rw [hlast,Fin.val_last]
      omega
    rw [G.outerWord_joint hpatch _ hnext,G.joint_label]
    have he : i+1=0 := by apply Fin.ext; rw [Fin.val_add_one,ite_eq_left hlast]; rfl
    rw [he]
  · have hv : (i+1).val=i.val+1 := by rw [Fin.val_add_one,ite_eq_right hlast]
    have hnext : (j+1).val<leftLength (b:=b) (k:=k) := by
      rw [hj']
      dsimp [j,leftLength]
      have hn : i.val≠b+2 := fun hh => hlast (Fin.ext hh)
      omega
    rw [G.outerWord_left hpatch _ hnext]
    have he : i+1=⟨k+(j+1).val,by unfold leftLength at hnext; omega⟩ := Fin.ext (by
      change (i+1).val=k+(j+1).val
      rw [hv,hj']
      dsimp [j]
      omega)
    rw [he]

theorem right_boundary_word_edge (hpatch : k+2≤c+3) (i : Fin (c+3)) (hi : k ≤ i.val) :
    ∃ j : Fin (outB (b:=b) (c:=c) (k:=k)+3), (E.rim i).image G.right =
      {G.outerWord hpatch j,G.outerWord hpatch (j+1)} := by
  have hD := G.kD
  have hE := G.kE
  have hlen := G.outB_length hpatch
  have hk := G.positive
  let L := leftLength (b:=b) (k:=k)
  let R := rightLength (c:=c) (k:=k)
  have hL : 0<L := Nat.sub_pos_of_lt hD
  have hR : 2≤R := by dsimp [R,rightLength]; omega
  let j : Fin (outB (b:=b) (c:=c) (k:=k)+3) := ⟨L+(c+3-(i.val+1)),by
    rw [hlen]
    change L+(c+3-(i.val+1)) < L+R
    dsimp [R,rightLength]
    omega⟩
  have hj : L≤j.val := by dsimp [j]; omega
  have hjv : j.val=L+(c+3-(i.val+1)) := rfl
  refine ⟨j,?_⟩
  rw [DiskDomain.rim,image_insert,image_singleton,pair_comm]
  have hlabel : G.outerWord hpatch j=G.right (E.boundaryVertex (i+1)) := by
    by_cases hlast : i=Fin.last (c+2)
    · have hnext : j.val=L := by rw [hjv,hlast,Fin.val_last]; omega
      rw [G.outerWord_joint hpatch _ hnext]
      have he : i+1=0 := by apply Fin.ext; rw [Fin.val_add_one,ite_eq_left hlast]; rfl
      rw [he]
    · have hnext : L<j.val := by
        rw [hjv]
        have hn : i.val≠c+2 := fun h => hlast (Fin.ext h)
        omega
      rw [G.outerWord_right hpatch _ hnext]
      congr 2
      apply Fin.ext
      rw [Fin.val_add_one,ite_eq_right hlast]
      change c+3-(j.val-L)=i.val+1
      rw [hjv]
      omega
  rw [hlabel]
  by_cases hlow : i.val=k
  · have hnext : (j+1).val=0 := by
      rw [G.outNext_val hpatch,ite_eq_left]
      change j.val+1=L+R
      rw [hjv,hlow]
      dsimp [R,rightLength]
      omega
    have hnext' : (j+1).val<leftLength (b:=b) (k:=k) := by rw [hnext]; exact hL
    rw [G.outerWord_left hpatch _ hnext']
    have he : (⟨k+(j+1).val,by
      have := G.kD
      unfold leftLength at hnext'
      omega⟩:Fin (b+3))=⟨k,G.kD⟩ := Fin.ext (by change k+(j+1).val=k; omega)
    rw [he,G.start_label]
    have hi' : i=⟨k,G.kE⟩ := Fin.ext hlow
    rw [hi']
  · have hnext : (j+1).val=j.val+1 := by
      rw [G.outNext_val hpatch,ite_eq_right]
      change j.val+1≠L+R
      rw [hjv]
      dsimp [R,rightLength]
      omega
    have hnext' : L<(j+1).val := by omega
    rw [G.outerWord_right hpatch _ hnext']
    have he : i=⟨c+3-((j+1).val-L),by omega⟩ := Fin.ext (by
      change i.val=c+3-((j+1).val-L)
      rw [hnext,hjv]
      omega)
    rw [← he]

end ArcGlue
end
end RandomThresholds.LocalGlobal
