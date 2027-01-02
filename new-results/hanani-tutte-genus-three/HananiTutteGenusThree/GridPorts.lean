import HananiTutteGenusThree.GridFaceCount
import HananiTutteGenusThree.GridRouteAdj

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def corner (c : Cell) (i j : Bool) : Coord :=
  (if i then high c.1 else low c.1, if j then high c.2 else low c.2)

theorem corner_mem (c : Cell) (i j : Bool) : corner c i j∈unitSquare c := by
  cases i <;> cases j <;> simp [corner,unitSquare]

theorem corner_neighbors (c : Cell) (i j : Bool) {q : Coord}
    (hq:q∈unitSquare c) (h:GridStep (corner c i j) q) :
    q=corner c (!i) j ∨ q=corner c i (!j) := by
  rcases q with ⟨qx,qy⟩
  simp only [unitSquare,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Fin.ext_iff,low,high] at hq
  cases i <;> cases j <;> simp [GridStep,corner,low,high,Fin.ext_iff] at h ⊢ <;> omega

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

theorem shortFace_corner_ports (f : R.ShortFace) (c : Cell)
    (heq : R.shortVertices f=(unitSquare c).image Sum.inl) (i j : Bool) :
    ∃ x y : Dart, tail x=.inl (corner c i j) ∧ tail y=.inl (corner c i j) ∧
      R.ribbon.next x=y ∧ R.ribbon.face y=f.val ∧
      ((head x=.inl (corner c (!i) j) ∧ head y=.inl (corner c i (!j))) ∨
       (head x=.inl (corner c i (!j)) ∧ head y=.inl (corner c (!i) j))) := by
  have hA : Sum.inl (corner c i j) ∈ R.shortVertices f := by
    rw [heq]
    exact Finset.mem_image.2 ⟨corner c i j,corner_mem c i j,rfl⟩
  change Sum.inl (corner c i j) ∈ Finset.univ.image (fun i => tail (R.shortDart f i)) at hA
  obtain ⟨k,_,hi⟩ := Finset.mem_image.1 hA
  let y := R.shortDart f k
  let a := R.shortDart f (k-1)
  let x := rev a
  have ha : R.ribbon.next (R.ribbon.rev a)=y := by
    have h := R.shortDart_succ f (k-1)
    rw [sub_add_cancel] at h
    exact h
  have ht : tail x=.inl (corner c i j) := (R.faceNext_tail ha).symm.trans hi
  have hnext : R.ribbon.next x=y := by simpa only [R.rev_eq] using ha
  have hface : R.ribbon.face y=f.val := (R.shortDart_cover f y).2 ⟨k,rfl⟩
  have hxmem : head x∈R.shortVertices f := by
    unfold shortVertices
    refine Finset.mem_image.2 ⟨k-1,Finset.mem_univ _,?_⟩
    exact (head_rev a).symm
  have hymem : head y∈R.shortVertices f := by
    unfold shortVertices
    refine Finset.mem_image.2 ⟨k+1,Finset.mem_univ _,?_⟩
    exact R.faceNext_tail (R.shortDart_succ f k)
  rw [heq] at hxmem hymem
  obtain ⟨p,hp,hxp⟩ := Finset.mem_image.1 hxmem
  obtain ⟨q,hq,hyq⟩ := Finset.mem_image.1 hymem
  have hxstep := adj_gridStep (show Adj (.inl (corner c i j)) (.inl p) from ⟨x,ht,hxp.symm⟩)
  have hystep := adj_gridStep (show Adj (.inl (corner c i j)) (.inl q) from ⟨y,hi,hyq.symm⟩)
  have hne : head x≠head y := by
    intro hh
    have he : x=y := dart_endpoints_injective (Prod.ext (ht.trans hi.symm) hh)
    exact R.ribbon.next_ne x (hnext.trans he.symm)
  refine ⟨x,y,ht,hi,hnext,hface,?_⟩
  rcases corner_neighbors c i j hp hxstep with h|h <;> rcases corner_neighbors c i j hq hystep with h'|h'
  · exact False.elim (hne (hxp.symm.trans ((congrArg Sum.inl (h.trans h'.symm)).trans hyq)))
  · exact .inl ⟨hxp.symm.trans (congrArg Sum.inl h),hyq.symm.trans (congrArg Sum.inl h')⟩
  · exact .inr ⟨hxp.symm.trans (congrArg Sum.inl h),hyq.symm.trans (congrArg Sum.inl h')⟩
  · exact False.elim (hne (hxp.symm.trans ((congrArg Sum.inl (h.trans h'.symm)).trans hyq)))

theorem good_cell_corner_adjacent (c : Cell) (hc:c∈R.goodCells) (i j : Bool) :
    ∀ x y : Dart, tail x=.inl (corner c i j) → tail y=.inl (corner c i j) →
      head x=.inl (corner c (!i) j) → head y=.inl (corner c i (!j)) →
      R.ribbon.next x=y ∨ R.ribbon.next y=x := by
  obtain ⟨f,_,hf⟩ := Finset.mem_image.1 hc
  have he := R.faceCell_spec f
  rw [hf] at he
  obtain ⟨a,b,hta,htb,hn,_,hdir⟩ := R.shortFace_corner_ports f c he i j
  intro x y htx hty hhx hhy
  rcases hdir with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hx : a=x := dart_endpoints_injective (Prod.ext (hta.trans htx.symm) (ha.trans hhx.symm))
    have hy : b=y := dart_endpoints_injective (Prod.ext (htb.trans hty.symm) (hb.trans hhy.symm))
    exact .inl (hx ▸ hy ▸ hn)
  · have hx : a=y := dart_endpoints_injective (Prod.ext (hta.trans hty.symm) (ha.trans hhy.symm))
    have hy : b=x := dart_endpoints_injective (Prod.ext (htb.trans htx.symm) (hb.trans hhx.symm))
    exact .inr (hx ▸ hy ▸ hn)

end GridRotation

/-- Four distinct local darts with consecutive compass pairs adjacent in the
rotation must occur in compass order, or the reverse order. -/
theorem compass_orientation {D : Type} (r : Equiv.Perm D) (e n w s : D)
    (hen:e≠n) (hnw:n≠w) (hws:w≠s) (hse:s≠e) (hew:e≠w) (hns:n≠s)
    (h1:r e=n ∨ r n=e) (h2:r n=w ∨ r w=n)
    (h3:r w=s ∨ r s=w) (h4:r s=e ∨ r e=s) :
    (r e=n ∧ r n=w ∧ r w=s ∧ r s=e) ∨
    (r e=s ∧ r s=w ∧ r w=n ∧ r n=e) := by
  rcases h1 with h1|h1
  · apply Or.inl
    have h2' : r n=w := by
      rcases h2 with h|h
      · exact h
      · exact False.elim (hew (r.injective (h1.trans h.symm)))
    have h3' : r w=s := by
      rcases h3 with h|h
      · exact h
      · exact False.elim (hns (r.injective (h2'.trans h.symm)))
    have h4' : r s=e := by
      rcases h4 with h|h
      · exact h
      · exact False.elim (hns (h1.symm.trans h))
    exact ⟨h1,h2',h3',h4'⟩
  · apply Or.inr
    have h4' : r e=s := by
      rcases h4 with h|h
      · exact False.elim (hns (r.injective (h1.trans h.symm)))
      · exact h
    have h3' : r s=w := by
      rcases h3 with h|h
      · exact False.elim (hew (r.injective (h4'.trans h.symm)))
      · exact h
    have h2' : r w=n := by
      rcases h2 with h|h
      · exact False.elim (hns (r.injective (h.trans h3'.symm)))
      · exact h
    exact ⟨h4',h3',h2',h1⟩

#print axioms GridRotation.good_cell_corner_adjacent
#print axioms compass_orientation
end HananiTutteGenusThree.Grid
