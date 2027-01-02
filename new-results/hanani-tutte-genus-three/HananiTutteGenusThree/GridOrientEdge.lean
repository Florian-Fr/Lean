import HananiTutteGenusThree.GridCompass

set_option linter.unusedVariables false

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

theorem shortTail_injective (f : R.ShortFace) :
    Function.Injective (fun i : Fin 4 => tail (R.shortDart f i)) := by
  have h01 := adj_ne (R.faceNext_adj (R.shortDart_succ f 0))
  have h12 := adj_ne (R.faceNext_adj (R.shortDart_succ f 1))
  have h23 := adj_ne (R.faceNext_adj (R.shortDart_succ f 2))
  have h30 := adj_ne (R.faceNext_adj (R.shortDart_succ f 3))
  have h02 : tail (R.shortDart f 0)≠tail (R.shortDart f 2) := by
    intro h
    have hab := R.shortDart_succ f 0
    have hbc := R.shortDart_succ f 1
    have hr : R.shortDart f 1=rev (R.shortDart f 0) :=
      reverse_from_endpoints (R.faceNext_tail hab) ((R.faceNext_tail hbc).symm.trans h.symm)
    exact R.faceNext_no_backtrack hab hr
  have h13 : tail (R.shortDart f 1)≠tail (R.shortDart f 3) := by
    intro h
    have hab := R.shortDart_succ f 1
    have hbc := R.shortDart_succ f 2
    have hr : R.shortDart f 2=rev (R.shortDart f 1) :=
      reverse_from_endpoints (R.faceNext_tail hab) ((R.faceNext_tail hbc).symm.trans h.symm)
    exact R.faceNext_no_backtrack hab hr
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact False.elim (h01 h)
    | exact False.elim (h01 h.symm)
    | exact False.elim (h12 h)
    | exact False.elim (h12 h.symm)
    | exact False.elim (h23 h)
    | exact False.elim (h23 h.symm)
    | exact False.elim (h30 h)
    | exact False.elim (h30 h.symm)
    | exact False.elim (h02 h)
    | exact False.elim (h02 h.symm)
    | exact False.elim (h13 h)
    | exact False.elim (h13 h.symm)

theorem shortFace_unique_tail (f : R.ShortFace) {x y : Dart}
    (hx:R.ribbon.face x=f.val) (hy:R.ribbon.face y=f.val) (ht:tail x=tail y) : x=y := by
  obtain ⟨i,hi⟩ := (R.shortDart_cover f x).1 hx
  obtain ⟨j,hj⟩ := (R.shortDart_cover f y).1 hy
  have he : i=j := R.shortTail_injective f (by change tail (R.shortDart f i)=tail (R.shortDart f j); rw [hi,hj,ht])
  exact hi.symm.trans (he ▸ hj)

/-- For a fixed facial square, its two darts at the selected corner have
one directed adjacency, and the successor is precisely the face dart there. -/
theorem shortFace_corner_direction (f : R.ShortFace) (c : Cell)
    (heq : R.shortVertices f=(unitSquare c).image Sum.inl) (i j : Bool)
    (x y : Dart) (htx:tail x=.inl (corner c i j)) (hty:tail y=.inl (corner c i j))
    (hhx:head x=.inl (corner c (!i) j)) (hhy:head y=.inl (corner c i (!j))) :
    (R.ribbon.next x=y ∧ R.ribbon.face y=f.val) ∨
    (R.ribbon.next y=x ∧ R.ribbon.face x=f.val) := by
  obtain ⟨a,b,hta,htb,hn,hfb,hdir⟩ := R.shortFace_corner_ports f c heq i j
  rcases hdir with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hx : a=x := dart_endpoints_injective (Prod.ext (hta.trans htx.symm) (ha.trans hhx.symm))
    have hy : b=y := dart_endpoints_injective (Prod.ext (htb.trans hty.symm) (hb.trans hhy.symm))
    exact .inl ⟨hx ▸ hy ▸ hn,hy ▸ hfb⟩
  · have hx : a=y := dart_endpoints_injective (Prod.ext (hta.trans hty.symm) (ha.trans hhy.symm))
    have hy : b=x := dart_endpoints_injective (Prod.ext (htb.trans htx.symm) (hb.trans hhx.symm))
    exact .inr ⟨hx ▸ hy ▸ hn,hy ▸ hfb⟩

/-- Adjacent corners of one facial square acquire consistent oriented local
orders: x,w are the reversed darts of the shared edge, y,z the other side darts. -/
theorem facial_edge_orientation (f : R.ShortFace) (x y w z : Dart)
    (hrev:rev x=w) (ht:tail w=tail z) (hx:tail x=tail y)
    (h1:(R.ribbon.next x=y ∧ R.ribbon.face y=f.val) ∨
        (R.ribbon.next y=x ∧ R.ribbon.face x=f.val))
    (h2:(R.ribbon.next w=z ∧ R.ribbon.face z=f.val) ∨
        (R.ribbon.next z=w ∧ R.ribbon.face w=f.val))
    (hxy:x≠y) (hwz:w≠z) :
    (R.ribbon.next x=y ∧ R.ribbon.next z=w) ∨
    (R.ribbon.next y=x ∧ R.ribbon.next w=z) := by
  have he : R.ribbon.rev w=x := by rw [←hrev,R.rev_eq,rev_rev]
  have he' : R.ribbon.rev x=w := by rw [R.rev_eq,hrev]
  rcases h1 with ⟨h1,hfy⟩|⟨h1,hfx⟩ <;> rcases h2 with ⟨h2,hfz⟩|⟨h2,hfw⟩
  · have hh := R.ribbon.face_next_rev w
    rw [he,h1,hfy] at hh
    exact False.elim (hwz (R.shortFace_unique_tail f hh.symm hfz ht))
  · exact .inl ⟨h1,h2⟩
  · exact .inr ⟨h1,h2⟩
  · have hh := R.ribbon.face_next_rev w
    rw [he] at hh
    have hn := R.ribbon.vertex_next x
    have ht' : tail (R.ribbon.next x)=tail x := by simpa only [R.vertex_eq] using hn
    have hfix : R.ribbon.next x=x := R.shortFace_unique_tail f (hh.trans hfw) hfx ht'
    exact False.elim (R.ribbon.next_ne x hfix)

end GridRotation

#print axioms GridRotation.facial_edge_orientation
end HananiTutteGenusThree.Grid
