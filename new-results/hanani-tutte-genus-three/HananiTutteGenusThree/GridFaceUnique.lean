import HananiTutteGenusThree.GridFacesGeom

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

namespace GridRotation

variable {F : Type} [DecidableEq F] (R : GridRotation F)

theorem shortFace_ports (f : R.ShortFace) (c : Cell)
    (heq : R.shortVertices f=(unitSquare c).image Sum.inl) :
    ∃ x y : Dart, tail x=.inl (anchorCorner c) ∧ tail y=.inl (anchorCorner c) ∧
      R.ribbon.next x=y ∧ R.ribbon.face y=f.val ∧
      ((head x=.inl (anchorH c) ∧ head y=.inl (anchorV c)) ∨
       (head x=.inl (anchorV c) ∧ head y=.inl (anchorH c))) := by
  have hA : Sum.inl (anchorCorner c) ∈ R.shortVertices f := by
    rw [heq]
    exact Finset.mem_image.2 ⟨anchorCorner c,anchor_mem c,rfl⟩
  change Sum.inl (anchorCorner c) ∈ Finset.univ.image (fun i => tail (R.shortDart f i)) at hA
  obtain ⟨i,_,hi⟩ := Finset.mem_image.1 hA
  let y := R.shortDart f i
  let a := R.shortDart f (i-1)
  let x := rev a
  have ha : R.ribbon.next (R.ribbon.rev a)=y := by
    have h := R.shortDart_succ f (i-1)
    rw [sub_add_cancel] at h
    exact h
  have ht : tail x=.inl (anchorCorner c) := (R.faceNext_tail ha).symm.trans hi
  have hnext : R.ribbon.next x=y := by simpa only [R.rev_eq] using ha
  have hface : R.ribbon.face y=f.val := (R.shortDart_cover f y).2 ⟨i,rfl⟩
  have hxmem : head x∈R.shortVertices f := by
    unfold shortVertices
    refine Finset.mem_image.2 ⟨i-1,Finset.mem_univ _,?_⟩
    exact (head_rev a).symm
  have hymem : head y∈R.shortVertices f := by
    unfold shortVertices
    refine Finset.mem_image.2 ⟨i+1,Finset.mem_univ _,?_⟩
    exact R.faceNext_tail (R.shortDart_succ f i)
  rw [heq] at hxmem hymem
  obtain ⟨p,hp,hxp⟩ := Finset.mem_image.1 hxmem
  obtain ⟨q,hq,hyq⟩ := Finset.mem_image.1 hymem
  have hxstep := adj_gridStep (show Adj (.inl (anchorCorner c)) (.inl p) from ⟨x,ht,hxp.symm⟩)
  have hystep := adj_gridStep (show Adj (.inl (anchorCorner c)) (.inl q) from ⟨y,hi,hyq.symm⟩)
  have hne : head x≠head y := by
    intro hh
    have he : x=y := dart_endpoints_injective (Prod.ext (ht.trans hi.symm) hh)
    exact R.ribbon.next_ne x (hnext.trans he.symm)
  refine ⟨x,y,ht,hi,hnext,hface,?_⟩
  rcases anchor_neighbors c hp hxstep with h|h <;> rcases anchor_neighbors c hq hystep with h'|h'
  · exact False.elim (hne (hxp.symm.trans ((congrArg Sum.inl (h.trans h'.symm)).trans hyq)))
  · exact .inl ⟨hxp.symm.trans (congrArg Sum.inl h),hyq.symm.trans (congrArg Sum.inl h')⟩
  · exact .inr ⟨hxp.symm.trans (congrArg Sum.inl h),hyq.symm.trans (congrArg Sum.inl h')⟩
  · exact False.elim (hne (hxp.symm.trans ((congrArg Sum.inl (h.trans h'.symm)).trans hyq)))

/-- A cycle of a vertex permutation containing three distinct darts cannot be a two-cycle. -/
theorem next_two_ne_of_three (d e f : Dart) (he:tail e=tail d) (hf:tail f=tail d)
    (hde:d≠e) (hdf:d≠f) (hef:e≠f) :
    R.ribbon.next (R.ribbon.next d)≠d := by
  let C := R.ribbon.vertex_cycle (R.ribbon.vertex d)
  have hV1 : R.ribbon.vertex e=R.ribbon.vertex d := by simpa only [R.vertex_eq] using he
  have hV2 : R.ribbon.vertex f=R.ribbon.vertex d := by simpa only [R.vertex_eq] using hf
  obtain ⟨i,hi⟩ := (C.cover d).1 rfl
  obtain ⟨j,hj⟩ := (C.cover e).1 hV1
  obtain ⟨k,hk⟩ := (C.cover f).1 hV2
  have hij : i.val≠j.val := fun h => hde (hi.symm.trans ((congrArg C.pos (Fin.ext h)).trans hj))
  have hik : i.val≠k.val := fun h => hdf (hi.symm.trans ((congrArg C.pos (Fin.ext h)).trans hk))
  have hjk : j.val≠k.val := fun h => hef (hj.symm.trans ((congrArg C.pos (Fin.ext h)).trans hk))
  have hi' := i.isLt
  have hj' := j.isLt
  have hk' := k.isLt
  have hlen : 3≤C.n+2 := by omega
  intro h
  have hh1 := C.succ i
  have hh2 := C.succ (i+1)
  have hh3 : C.pos (i+1+1)=C.pos i := by
    calc
      _ = R.ribbon.next (C.pos (i+1)) := hh2.symm
      _ = R.ribbon.next (R.ribbon.next (C.pos i)) := congrArg R.ribbon.next hh1.symm
      _ = R.ribbon.next (R.ribbon.next d) := by rw [hi]
      _ = d := h
      _ = _ := hi.symm
  have hidx := C.inj hh3
  have ht : (1 : Fin (C.n+2))+1=0 := by
    apply add_left_cancel (a:=i)
    simpa only [add_assoc,add_zero] using hidx
  have hh := congrArg Fin.val ht
  simp only [Fin.val_add,Fin.val_one,Fin.val_zero] at hh
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  omega

/-- A single unit square cannot be a face in both directions, because a corner has
at least three incident darts. Therefore short faces inject into the one million cells. -/
theorem faceCell_injective : Function.Injective R.faceCell := by
  intro f g he
  let c := R.faceCell f
  have hf : R.shortVertices f=(unitSquare c).image Sum.inl := R.faceCell_spec f
  have hg : R.shortVertices g=(unitSquare c).image Sum.inl := by rw [R.faceCell_spec g,← he]
  obtain ⟨x,y,hx,hy,hxy,hfy,hports⟩ := R.shortFace_ports f c hf
  obtain ⟨x',y',hx',hy',hxy',hgy',hports'⟩ := R.shortFace_ports g c hg
  have hsame (hh : head y=head y') : f=g := by
    have heq : y=y' := dart_endpoints_injective (Prod.ext (hy.trans hy'.symm) hh)
    apply Subtype.ext
    exact hfy.symm.trans ((congrArg R.ribbon.face heq).trans hgy')
  have hswap (h1 : head x=head y') (h2 : head x'=head y) :
      R.ribbon.next y'=y ∧ R.ribbon.next y=y' := by
    have h1' : x=y' := dart_endpoints_injective (Prod.ext (hx.trans hy'.symm) h1)
    have h2' : x'=y := dart_endpoints_injective (Prod.ext (hx'.trans hy.symm) h2)
    exact ⟨h1' ▸ hxy,h2' ▸ hxy'⟩
  rcases hports with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hports' with ⟨h1',h2'⟩|⟨h1',h2'⟩
  · exact hsame (h2.trans h2'.symm)
  · obtain ⟨ha,hb⟩ := hswap (h1.trans h2'.symm) (h1'.trans h2.symm)
    obtain ⟨e,f,he,hf,hde,hdf,hef⟩ := anchor_three_darts c y' hy' h2'
    exact False.elim (R.next_two_ne_of_three y' e f he hf hde hdf hef (by rw [ha,hb]))
  · obtain ⟨ha,hb⟩ := hswap (h1.trans h2'.symm) (h1'.trans h2.symm)
    obtain ⟨e,f,he,hf,hde,hdf,hef⟩ := anchor_three_darts c y hy h2
    exact False.elim (R.next_two_ne_of_three y e f he hf hde hdf hef (by rw [hb,ha]))
  · exact hsame (h2.trans h2'.symm)

#print axioms faceCell_injective

end GridRotation
end HananiTutteGenusThree.Grid
